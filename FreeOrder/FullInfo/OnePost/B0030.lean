import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile82944
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOnePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q30xRead1 : Source := (Grid.page86016.discount.slice 0 1)
private theorem q30xRead1Ok : q30xRead1.Valid 1 Sample.v :=
  (Grid.verified86016.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q30xRead2 : Source := (Grid.page92160.discount.slice 0 1)
private theorem q30xRead2Ok : q30xRead2.Valid 1 Sample.v :=
  (Grid.verified92160.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q30xRead3 : Source := (Grid.page0.discount.slice 18 1)
private theorem q30xRead3Ok : q30xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=18) (m:=1) (by decide +kernel))
private def q30xRead4 : Source := (Grid.page0.discount.slice 19 1)
private theorem q30xRead4Ok : q30xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=19) (m:=1) (by decide +kernel))
private def q30xRead5 : Source := (Grid.page8704.discount.slice 353 1)
private theorem q30xRead5Ok : q30xRead5.Valid 1 Sample.v :=
  (Grid.verified8704.1.slice (i:=353) (m:=1) (by decide +kernel))
private def q30xRead6 : Source := (Grid.page8704.discount.slice 354 1)
private theorem q30xRead6Ok : q30xRead6.Valid 1 Sample.v :=
  (Grid.verified8704.1.slice (i:=354) (m:=1) (by decide +kernel))
private def q30xRead7 : Source := (Grid.page2560.discount.slice 353 1)
private theorem q30xRead7Ok : q30xRead7.Valid 1 Sample.v :=
  (Grid.verified2560.1.slice (i:=353) (m:=1) (by decide +kernel))
private def q30xRead8 : Source := (Grid.page8704.discount.slice 482 1)
private theorem q30xRead8Ok : q30xRead8.Valid 1 Sample.v :=
  (Grid.verified8704.1.slice (i:=482) (m:=1) (by decide +kernel))
private def q30xRead9 : Source := (Grid.aux82944.phi.slice 29 1)
private theorem q30xRead9Ok : q30xRead9.Valid 1 Sample.phi :=
  (Grid.certified82944.phi.slice (i:=29) (m:=1) (by decide +kernel))
private def q30xRead10 : Source := (Grid.aux82944.dphi.slice 29 1)
private theorem q30xRead10Ok : q30xRead10.Valid 1 Sample.dphi :=
  (Grid.certified82944.dphi.slice (i:=29) (m:=1) (by decide +kernel))
private def q30xRead11 : Source := (Grid.aux82944.dphi.slice 30 1)
private theorem q30xRead11Ok : q30xRead11.Valid 1 Sample.dphi :=
  (Grid.certified82944.dphi.slice (i:=30) (m:=1) (by decide +kernel))
private def q30xRead12 : Source := (Grid.aux82944.phi.slice 159 1)
private theorem q30xRead12Ok : q30xRead12.Valid 1 Sample.phi :=
  (Grid.certified82944.phi.slice (i:=159) (m:=1) (by decide +kernel))
private def q30xRead13 : Source := (Grid.aux82944.dphi.slice 159 1)
private theorem q30xRead13Ok : q30xRead13.Valid 1 Sample.dphi :=
  (Grid.certified82944.dphi.slice (i:=159) (m:=1) (by decide +kernel))
private def q30xRead14 : Source := (Grid.aux82944.dphi.slice 160 1)
private theorem q30xRead14Ok : q30xRead14.Valid 1 Sample.dphi :=
  (Grid.certified82944.dphi.slice (i:=160) (m:=1) (by decide +kernel))
private def q30xRead15 : Source := (Grid.aux82944.sinc.slice 29 1)
private theorem q30xRead15Ok : q30xRead15.Valid 1 Sample.sinc :=
  (Grid.certified82944.sinc.slice (i:=29) (m:=1) (by decide +kernel))
private def q30xRead16 : Source := (Grid.aux82944.sinc.slice 160 1)
private theorem q30xRead16Ok : q30xRead16.Valid 1 Sample.sinc :=
  (Grid.certified82944.sinc.slice (i:=160) (m:=1) (by decide +kernel))
private def q30xRead17 : Source := (Grid.aux82944.th.slice 29 1)
private theorem q30xRead17Ok : q30xRead17.Valid 1 Sample.th :=
  (Grid.certified82944.th.slice (i:=29) (m:=1) (by decide +kernel))
private def q30xRead18 : Source := (Grid.aux82944.th.slice 160 1)
private theorem q30xRead18Ok : q30xRead18.Valid 1 Sample.th :=
  (Grid.certified82944.th.slice (i:=160) (m:=1) (by decide +kernel))
def q30xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x040000024dd2f1aa,true⟩,⟨0x04000003126e978e,true⟩⟩,⟨⟨0x0408cad000000000,true⟩,⟨0x040bb8c000000000,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400180000000000,true⟩⟩⟩
def q30xContract : ContractData := ⟨⟨q30xRead1,q30xRead2⟩,⟨⟨0x0400000120000000,true⟩,⟨q30xRead3,q30xRead4⟩⟩,⟨⟨0x0400023610000000,true⟩,⟨q30xRead5,q30xRead6⟩⟩,⟨0x04005355555542ab,0x04006f1c71c71bad⟩,⟨q30xRead7,q30xRead8⟩,⟨⟨q30xRead9,⟨q30xRead10,q30xRead11⟩⟩,⟨q30xRead12,⟨q30xRead13,q30xRead14⟩⟩⟩,⟨q30xRead15,q30xRead16⟩,⟨q30xRead17,q30xRead18⟩,⟨⟨0x04000102eb3012bd,0x040001515983a26b⟩,⟨0x040037e375d9dd19,0x04006472497f735a⟩,⟨0x040000001d124620,0x040000001d1dd94a⟩,⟨0x0400000000000000,true⟩,⟨0x04000a8c970e06d3,true⟩⟩⟩
theorem q30xContractValid : q30xContract.Valid 1 := ⟨⟨q30xRead1Ok,q30xRead2Ok⟩,⟨q30xRead3Ok,q30xRead4Ok⟩,⟨q30xRead5Ok,q30xRead6Ok⟩,⟨q30xRead7Ok,q30xRead8Ok⟩,⟨⟨q30xRead9Ok,⟨q30xRead10Ok,q30xRead11Ok⟩⟩,⟨q30xRead12Ok,⟨q30xRead13Ok,q30xRead14Ok⟩⟩⟩,⟨q30xRead15Ok,q30xRead16Ok⟩,⟨q30xRead17Ok,q30xRead18Ok⟩⟩
theorem q30xCheck : Wide.empty q30xContract 1 .post q30xInput = true := by decide +kernel
theorem q30xDone  : Solved pMiddleOne .post 1 1 q30xInput := Wide.empty_correct q30xContractValid q30xCheck
end FreeOrder.FullInfo.Packed.GenOnePost
