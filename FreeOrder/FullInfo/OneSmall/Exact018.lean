import FreeOrder.FullInfo.BatchLinks
import FreeOrder.FullInfo.OneSmall.Exact006
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.FullInfo.ExactPayment
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q89xInput : Cubes := tailSetInput.drop 48
theorem q89xDone : Solved pMiddleOne .small 84 1 q89xInput :=
  (tailSetDone.slice (a:=48) (m:=1) (by decide +kernel)).of_first
def q90xInput : Cubes := tailSetInput.drop 49
theorem q90xDone : Solved pMiddleOne .small 81 1 q90xInput :=
  (tailSetDone.slice (a:=49) (m:=1) (by decide +kernel)).of_first
def q91xInput : Cubes := tailSetInput.drop 50
theorem q91xDone : Solved pMiddleOne .small 81 1 q91xInput :=
  (tailSetDone.slice (a:=50) (m:=1) (by decide +kernel)).of_first
def q92xInput : Cubes := tailSetInput.drop 51
theorem q92xDone : Solved pMiddleOne .small 81 1 q92xInput :=
  (tailSetDone.slice (a:=51) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
