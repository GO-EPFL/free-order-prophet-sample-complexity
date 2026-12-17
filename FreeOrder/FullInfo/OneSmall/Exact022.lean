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
def q105xInput : Cubes := tailSetInput.drop 64
theorem q105xDone : Solved pMiddleOne .small 81 1 q105xInput :=
  (tailSetDone.slice (a:=64) (m:=1) (by decide +kernel)).of_first
def q106xInput : Cubes := tailSetInput.drop 65
theorem q106xDone : Solved pMiddleOne .small 82 1 q106xInput :=
  (tailSetDone.slice (a:=65) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
