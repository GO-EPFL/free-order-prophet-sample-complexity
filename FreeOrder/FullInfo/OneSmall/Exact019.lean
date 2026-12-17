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
def q93xInput : Cubes := tailSetInput.drop 52
theorem q93xDone : Solved pMiddleOne .small 81 1 q93xInput :=
  (tailSetDone.slice (a:=52) (m:=1) (by decide +kernel)).of_first
def q94xInput : Cubes := tailSetInput.drop 53
theorem q94xDone : Solved pMiddleOne .small 82 1 q94xInput :=
  (tailSetDone.slice (a:=53) (m:=1) (by decide +kernel)).of_first
def q95xInput : Cubes := tailSetInput.drop 54
theorem q95xDone : Solved pMiddleOne .small 84 1 q95xInput :=
  (tailSetDone.slice (a:=54) (m:=1) (by decide +kernel)).of_first
def q96xInput : Cubes := tailSetInput.drop 55
theorem q96xDone : Solved pMiddleOne .small 81 1 q96xInput :=
  (tailSetDone.slice (a:=55) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
