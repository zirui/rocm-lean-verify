import Startup256K384
import Startup256K512
import Startup256K640
import Startup256K1024

namespace GemmLaunch

theorem startup : ∀ k ∈ [384,512,640,1024], ∀ w : Fin 4, startupCheck false 256 k 0 0 w = some () := by
  intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact k256_384
  · exact k256_512
  · exact k256_640
  · exact k256_1024

end GemmLaunch
