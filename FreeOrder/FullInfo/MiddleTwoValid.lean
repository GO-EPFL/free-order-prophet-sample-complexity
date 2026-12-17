import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.Certificate.PanelBridge
open Cert Cert.Large
namespace FreeOrder.FullInfo

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
theorem middleTwo_valid : pMiddleTwo.valid = true := by decide +kernel
theorem middleTwo_xy : xy pMiddleTwo.a = true := by decide +kernel

end FreeOrder.FullInfo
