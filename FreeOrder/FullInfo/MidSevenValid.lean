import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.Certificate.PanelBridge

open Cert Cert.Large
namespace FreeOrder.FullInfo

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

theorem midSeven_valid : pMidSeven.valid = true := by decide +kernel
theorem midSeven_xy : xy pMidSeven.a = true := by decide +kernel

end FreeOrder.FullInfo
