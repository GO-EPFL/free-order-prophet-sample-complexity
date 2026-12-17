import FreeOrder.FullInfo.MiddleFour
import FreeOrder.Certificate.PanelBridge
open Cert Cert.Large
namespace FreeOrder.FullInfo

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
theorem middleFour_valid : pMiddleFour.valid = true := by decide +kernel
theorem middleFour_xy : xy pMiddleFour.a = true := by decide +kernel

end FreeOrder.FullInfo
