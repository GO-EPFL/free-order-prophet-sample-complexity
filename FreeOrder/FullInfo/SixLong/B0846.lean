import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile84480
import FreeOrder.FullInfo.HighGrid.Tile86528
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q846xRead1 : Source := (Grid.page86016.discount.slice 0 1)
private theorem q846xRead1Ok : q846xRead1.Valid 1 Sample.v :=
  (Grid.verified86016.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q846xRead2 : Source := (Grid.page92160.discount.slice 0 1)
private theorem q846xRead2Ok : q846xRead2.Valid 1 Sample.v :=
  (Grid.verified92160.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q846xRead3 : Source := (Grid.page0.discount.slice 115 1)
private theorem q846xRead3Ok : q846xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=115) (m:=1) (by decide +kernel))
private def q846xRead4 : Source := (Grid.page0.discount.slice 116 1)
private theorem q846xRead4Ok : q846xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=116) (m:=1) (by decide +kernel))
private def q846xRead5 : Source := (Grid.page5120.discount.slice 355 1)
private theorem q846xRead5Ok : q846xRead5.Valid 1 Sample.v :=
  (Grid.verified5120.1.slice (i:=355) (m:=1) (by decide +kernel))
private def q846xRead6 : Source := (Grid.page5120.discount.slice 356 1)
private theorem q846xRead6Ok : q846xRead6.Valid 1 Sample.v :=
  (Grid.verified5120.1.slice (i:=356) (m:=1) (by decide +kernel))
private def q846xRead7 : Source := (Grid.page0.discount.slice 0 1)
private theorem q846xRead7Ok : q846xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q846xRead8 : Source := (Grid.page7168.discount.slice 293 1)
private theorem q846xRead8Ok : q846xRead8.Valid 1 Sample.v :=
  (Grid.verified7168.1.slice (i:=293) (m:=1) (by decide +kernel))
private def q846xRead9 : Source := (Grid.aux84480.phi.slice 218 1)
private theorem q846xRead9Ok : q846xRead9.Valid 1 Sample.phi :=
  (Grid.certified84480.phi.slice (i:=218) (m:=1) (by decide +kernel))
private def q846xRead10 : Source := (Grid.aux84480.dphi.slice 218 1)
private theorem q846xRead10Ok : q846xRead10.Valid 1 Sample.dphi :=
  (Grid.certified84480.dphi.slice (i:=218) (m:=1) (by decide +kernel))
private def q846xRead11 : Source := (Grid.aux84480.dphi.slice 219 1)
private theorem q846xRead11Ok : q846xRead11.Valid 1 Sample.dphi :=
  (Grid.certified84480.dphi.slice (i:=219) (m:=1) (by decide +kernel))
private def q846xRead12 : Source := (Grid.aux86528.phi.slice 157 1)
private theorem q846xRead12Ok : q846xRead12.Valid 1 Sample.phi :=
  (Grid.certified86528.phi.slice (i:=157) (m:=1) (by decide +kernel))
private def q846xRead13 : Source := (Grid.aux86528.dphi.slice 157 1)
private theorem q846xRead13Ok : q846xRead13.Valid 1 Sample.dphi :=
  (Grid.certified86528.dphi.slice (i:=157) (m:=1) (by decide +kernel))
private def q846xRead14 : Source := (Grid.aux86528.dphi.slice 158 1)
private theorem q846xRead14Ok : q846xRead14.Valid 1 Sample.dphi :=
  (Grid.certified86528.dphi.slice (i:=158) (m:=1) (by decide +kernel))
private def q846xRead15 : Source := (Grid.aux84480.sinc.slice 218 1)
private theorem q846xRead15Ok : q846xRead15.Valid 1 Sample.sinc :=
  (Grid.certified84480.sinc.slice (i:=218) (m:=1) (by decide +kernel))
private def q846xRead16 : Source := (Grid.aux86528.sinc.slice 158 1)
private theorem q846xRead16Ok : q846xRead16.Valid 1 Sample.sinc :=
  (Grid.certified86528.sinc.slice (i:=158) (m:=1) (by decide +kernel))
private def q846xRead17 : Source := (Grid.aux84480.th.slice 218 1)
private theorem q846xRead17Ok : q846xRead17.Valid 1 Sample.th :=
  (Grid.certified84480.th.slice (i:=218) (m:=1) (by decide +kernel))
private def q846xRead18 : Source := (Grid.aux86528.th.slice 158 1)
private theorem q846xRead18Ok : q846xRead18.Valid 1 Sample.th :=
  (Grid.certified86528.th.slice (i:=158) (m:=1) (by decide +kernel))
def q846xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400000e147ae147,true⟩,⟨0x04000011a9fbe76d,true⟩⟩,⟨⟨0x040177f800000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q846xContract : ContractData := ⟨⟨q846xRead1,q846xRead2⟩,⟨⟨0x0400000730000000,true⟩,⟨q846xRead3,q846xRead4⟩⟩,⟨⟨0x0400015630000000,true⟩,⟨q846xRead5,q846xRead6⟩⟩,⟨0x04000e7e2519f834,0x0400122e8ba2e99b⟩,⟨q846xRead7,q846xRead8⟩,⟨⟨q846xRead9,⟨q846xRead10,q846xRead11⟩⟩,⟨q846xRead12,⟨q846xRead13,q846xRead14⟩⟩⟩,⟨q846xRead15,q846xRead16⟩,⟨q846xRead17,q846xRead18⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400073f128cfbe5,0x04000fa680e63139⟩,⟨0x04000000aa5136bd,0x04000000ae4ff6cf⟩,⟨0x0400000000000000,true⟩,⟨0x04000450515279c3,true⟩⟩⟩
theorem q846xContractValid : q846xContract.Valid 1 := ⟨⟨q846xRead1Ok,q846xRead2Ok⟩,⟨q846xRead3Ok,q846xRead4Ok⟩,⟨q846xRead5Ok,q846xRead6Ok⟩,⟨q846xRead7Ok,q846xRead8Ok⟩,⟨⟨q846xRead9Ok,⟨q846xRead10Ok,q846xRead11Ok⟩⟩,⟨q846xRead12Ok,⟨q846xRead13Ok,q846xRead14Ok⟩⟩⟩,⟨q846xRead15Ok,q846xRead16Ok⟩,⟨q846xRead17Ok,q846xRead18Ok⟩⟩
theorem q846xCheck : Wide.empty q846xContract 1 .long q846xInput = true := by decide +kernel
theorem q846xDone  : Solved pMidSix .long 1 1 q846xInput := Wide.empty_correct q846xContractValid q846xCheck
end FreeOrder.FullInfo.Packed.GenSixLong
