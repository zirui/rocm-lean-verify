"""Data-only plans against the frozen exchange and transpose specifications."""
import json
from pathlib import Path
import subprocess
import tempfile

check = Path(__file__).resolve().parents[1] / 'check.sh'
body = ['load','waitVM','put','waitLDS','barrier','get','waitLDS','store']
with tempfile.TemporaryDirectory() as tmp:
    for task, n in [('exchange', 128), ('fragment', 64)]:
        # Reverse all staged slots: these are not the two built-in plans.
        src = lambda i: 16*((i+64)%128 if n == 128 else i)
        get = lambda i: (i+64)%128 if n == 128 else 4*(i%16)+i//16
        rows = [[src(i), 16*(n-1-i), 16*(n-1-get(i))] for i in range(n)]
        path = Path(tmp) / 'plan.json'
        for kind, status in [('valid', 0), ('wrong-source', 21), ('unknown-op', 20)]:
            if kind == 'wrong-source': rows[0][0] = rows[1][0]
            path.write_text(json.dumps({'rows': rows, 'body': body if kind != 'unknown-op' else ['???']}))
            out = Path(tmp) / (task+'-'+kind)
            p = subprocess.run(['bash', check, out, path, '--plan-'+task], capture_output=True, text=True)
            assert p.returncode == status, (p.stdout, p.stderr)
            assert (out/'CPU.sha256').exists() == (status == 0)
            print(task, kind, p.stderr.strip() or 'proved', flush=True)
