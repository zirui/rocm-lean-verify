-- Two 32-word rows. Swap their left/right halves without mixing rows.
def source (i : Fin 64) := 32 * (i.val / 32) + (i.val + 16) % 32
