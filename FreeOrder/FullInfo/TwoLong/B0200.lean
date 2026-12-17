import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile77824
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q200xRead1 : Source := (Grid.page79872.discount.slice 0 1)
private theorem q200xRead1Ok : q200xRead1.Valid 1 Sample.v :=
  (Grid.verified79872.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q200xRead2 : Source := (Grid.page86016.discount.slice 0 1)
private theorem q200xRead2Ok : q200xRead2.Valid 1 Sample.v :=
  (Grid.verified86016.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q200xRead3 : Source := (Grid.page0.discount.slice 24 1)
private theorem q200xRead3Ok : q200xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=24) (m:=1) (by decide +kernel))
private def q200xRead4 : Source := (Grid.page0.discount.slice 25 1)
private theorem q200xRead4Ok : q200xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=25) (m:=1) (by decide +kernel))
private def q200xRead5 : Source := (Grid.page7680.discount.slice 331 1)
private theorem q200xRead5Ok : q200xRead5.Valid 1 Sample.v :=
  (Grid.verified7680.1.slice (i:=331) (m:=1) (by decide +kernel))
private def q200xRead6 : Source := (Grid.page7680.discount.slice 332 1)
private theorem q200xRead6Ok : q200xRead6.Valid 1 Sample.v :=
  (Grid.verified7680.1.slice (i:=332) (m:=1) (by decide +kernel))
private def q200xRead7 : Source := (Grid.page1536.discount.slice 331 1)
private theorem q200xRead7Ok : q200xRead7.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=331) (m:=1) (by decide +kernel))
private def q200xRead8 : Source := (Grid.page11776.discount.slice 468 1)
private theorem q200xRead8Ok : q200xRead8.Valid 1 Sample.v :=
  (Grid.verified11776.1.slice (i:=468) (m:=1) (by decide +kernel))
private def q200xRead9 : Source := (Grid.aux73728.phi.slice 43 1)
private theorem q200xRead9Ok : q200xRead9.Valid 1 Sample.phi :=
  (Grid.certified73728.phi.slice (i:=43) (m:=1) (by decide +kernel))
private def q200xRead10 : Source := (Grid.aux73728.dphi.slice 43 1)
private theorem q200xRead10Ok : q200xRead10.Valid 1 Sample.dphi :=
  (Grid.certified73728.dphi.slice (i:=43) (m:=1) (by decide +kernel))
private def q200xRead11 : Source := (Grid.aux73728.dphi.slice 44 1)
private theorem q200xRead11Ok : q200xRead11.Valid 1 Sample.dphi :=
  (Grid.certified73728.dphi.slice (i:=44) (m:=1) (by decide +kernel))
private def q200xRead12 : Source := (Grid.aux77824.phi.slice 181 1)
private theorem q200xRead12Ok : q200xRead12.Valid 1 Sample.phi :=
  (Grid.certified77824.phi.slice (i:=181) (m:=1) (by decide +kernel))
private def q200xRead13 : Source := (Grid.aux77824.dphi.slice 181 1)
private theorem q200xRead13Ok : q200xRead13.Valid 1 Sample.dphi :=
  (Grid.certified77824.dphi.slice (i:=181) (m:=1) (by decide +kernel))
private def q200xRead14 : Source := (Grid.aux77824.dphi.slice 182 1)
private theorem q200xRead14Ok : q200xRead14.Valid 1 Sample.dphi :=
  (Grid.certified77824.dphi.slice (i:=182) (m:=1) (by decide +kernel))
private def q200xRead15 : Source := (Grid.aux73728.sinc.slice 43 1)
private theorem q200xRead15Ok : q200xRead15.Valid 1 Sample.sinc :=
  (Grid.certified73728.sinc.slice (i:=43) (m:=1) (by decide +kernel))
private def q200xRead16 : Source := (Grid.aux77824.sinc.slice 182 1)
private theorem q200xRead16Ok : q200xRead16.Valid 1 Sample.sinc :=
  (Grid.certified77824.sinc.slice (i:=182) (m:=1) (by decide +kernel))
private def q200xRead17 : Source := (Grid.aux73728.th.slice 43 1)
private theorem q200xRead17Ok : q200xRead17.Valid 1 Sample.th :=
  (Grid.certified73728.th.slice (i:=43) (m:=1) (by decide +kernel))
private def q200xRead18 : Source := (Grid.aux77824.th.slice 182 1)
private theorem q200xRead18Ok : q200xRead18.Valid 1 Sample.th :=
  (Grid.certified77824.th.slice (i:=182) (m:=1) (by decide +kernel))
def q200xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x04000003126e978d,true⟩,⟨0x040000051eb851ec,true⟩⟩,⟨⟨0x0405dce000000000,true⟩,⟨0x040bb8c000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q200xContract : ContractData := ⟨⟨q200xRead1,q200xRead2⟩,⟨⟨0x0400000180000000,true⟩,⟨q200xRead3,q200xRead4⟩⟩,⟨⟨0x040001f4b0000000,true⟩,⟨q200xRead5,q200xRead6⟩⟩,⟨0x040031fffffffb50,0x0400535555555dcd⟩,⟨q200xRead7,q200xRead8⟩,⟨⟨q200xRead9,⟨q200xRead10,q200xRead11⟩⟩,⟨q200xRead12,⟨q200xRead13,q200xRead14⟩⟩⟩,⟨q200xRead15,q200xRead16⟩,⟨q200xRead17,q200xRead18⟩,⟨⟨0x04000100a650e2d9,0x040001ac008ff5af⟩,⟨0x04001e99daa55482,0x04004f5769e33173⟩,⟨0x04000000294b8cad,0x040000002baa4a3e⟩,⟨0x0400000000000000,true⟩,⟨0x0400096313c2b2cf,true⟩⟩⟩
theorem q200xContractValid : q200xContract.Valid 1 := ⟨⟨q200xRead1Ok,q200xRead2Ok⟩,⟨q200xRead3Ok,q200xRead4Ok⟩,⟨q200xRead5Ok,q200xRead6Ok⟩,⟨q200xRead7Ok,q200xRead8Ok⟩,⟨⟨q200xRead9Ok,⟨q200xRead10Ok,q200xRead11Ok⟩⟩,⟨q200xRead12Ok,⟨q200xRead13Ok,q200xRead14Ok⟩⟩⟩,⟨q200xRead15Ok,q200xRead16Ok⟩,⟨q200xRead17Ok,q200xRead18Ok⟩⟩
theorem q200xCheck : Wide.empty q200xContract 1 .long q200xInput = true := by decide +kernel
theorem q200xDone  : Solved pMiddleTwo .long 1 1 q200xInput := Wide.empty_correct q200xContractValid q200xCheck
end FreeOrder.FullInfo.Packed.GenTwoLong
