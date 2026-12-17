import FreeOrder.Certificate.PanelData
import FreeOrder.Certificate.PanelBridge
open Cert Cert.Large

namespace FreeOrder.FullInfo

/-! A sparse potential for weights in the interval [0.002,0.006]. -/
def pMiddleZero : Panel :=
⟨2,6,1728136590612,320184176959,-29560135919,1187336332725,-2549259399227,2697093517449,2682570730115,-9740853943047,0,116095253192,1004435970,3870627745,
(.arm .y (.num (-22569064573)) (.arm .y (.num (3324082023)) (.num (83596899593)))),
(.arm .x (.arm .y (.num (-21909834634)) (.arm .y (.num (91064084528)) (.arm .y (.num (71199477914)) (.num (56762524720))))) (.arm .y (.num (-128244315750)) (.arm .y (.num (80711912627)) (.arm .y (.num (-231097073974)) (.num (-153498170978))))))⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
theorem middleZero_valid : pMiddleZero.valid = true := by decide +kernel
theorem middleZero_xy : xy pMiddleZero.a = true := by decide +kernel

end FreeOrder.FullInfo
