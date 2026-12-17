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
def q69xInput : Cubes := tailSetInput.drop 28
theorem q69xDone : Solved pMiddleOne .small 81 1 q69xInput :=
  (tailSetDone.slice (a:=28) (m:=1) (by decide +kernel)).of_first
def q70xInput : Cubes := tailSetInput.drop 29
theorem q70xDone : Solved pMiddleOne .small 82 1 q70xInput :=
  (tailSetDone.slice (a:=29) (m:=1) (by decide +kernel)).of_first
def q71xInput : Cubes := tailSetInput.drop 30
theorem q71xDone : Solved pMiddleOne .small 84 1 q71xInput :=
  (tailSetDone.slice (a:=30) (m:=1) (by decide +kernel)).of_first
def q72xInput : Cubes := tailSetInput.drop 31
theorem q72xDone : Solved pMiddleOne .small 81 1 q72xInput :=
  (tailSetDone.slice (a:=31) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
