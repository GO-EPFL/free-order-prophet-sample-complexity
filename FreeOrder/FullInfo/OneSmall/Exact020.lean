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
def q97xInput : Cubes := tailSetInput.drop 56
theorem q97xDone : Solved pMiddleOne .small 81 1 q97xInput :=
  (tailSetDone.slice (a:=56) (m:=1) (by decide +kernel)).of_first
def q98xInput : Cubes := tailSetInput.drop 57
theorem q98xDone : Solved pMiddleOne .small 81 1 q98xInput :=
  (tailSetDone.slice (a:=57) (m:=1) (by decide +kernel)).of_first
def q99xInput : Cubes := tailSetInput.drop 58
theorem q99xDone : Solved pMiddleOne .small 81 1 q99xInput :=
  (tailSetDone.slice (a:=58) (m:=1) (by decide +kernel)).of_first
def q100xInput : Cubes := tailSetInput.drop 59
theorem q100xDone : Solved pMiddleOne .small 82 1 q100xInput :=
  (tailSetDone.slice (a:=59) (m:=1) (by decide +kernel)).of_first
end FreeOrder.FullInfo.Packed.GenOneSmall
