import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile81408
import FreeOrder.FullInfo.HighGrid.Tile81920
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenRawNineLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q254xRead1 : Source := (Grid.page79872.discount.slice 0 1)
private theorem q254xRead1Ok : q254xRead1.Valid 1 Sample.v :=
  (Grid.verified79872.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q254xRead2 : Source := (Grid.page86016.discount.slice 0 1)
private theorem q254xRead2Ok : q254xRead2.Valid 1 Sample.v :=
  (Grid.verified86016.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q254xRead3 : Source := (Grid.page0.discount.slice 229 1)
private theorem q254xRead3Ok : q254xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=229) (m:=1) (by decide +kernel))
private def q254xRead4 : Source := (Grid.page0.discount.slice 230 1)
private theorem q254xRead4Ok : q254xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=230) (m:=1) (by decide +kernel))
private def q254xRead5 : Source := (Grid.page3584.discount.slice 442 1)
private theorem q254xRead5Ok : q254xRead5.Valid 1 Sample.v :=
  (Grid.verified3584.1.slice (i:=442) (m:=1) (by decide +kernel))
private def q254xRead6 : Source := (Grid.page3584.discount.slice 443 1)
private theorem q254xRead6Ok : q254xRead6.Valid 1 Sample.v :=
  (Grid.verified3584.1.slice (i:=443) (m:=1) (by decide +kernel))
private def q254xRead7 : Source := (Grid.page0.discount.slice 0 1)
private theorem q254xRead7Ok : q254xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q254xRead8 : Source := (Grid.page4096.discount.slice 84 1)
private theorem q254xRead8Ok : q254xRead8.Valid 1 Sample.v :=
  (Grid.verified4096.1.slice (i:=84) (m:=1) (by decide +kernel))
private def q254xRead9 : Source := (Grid.aux81664.phi.slice 171 1)
private theorem q254xRead9Ok : q254xRead9.Valid 1 Sample.phi :=
  (Grid.certified81664.phi.slice (i:=171) (m:=1) (by decide +kernel))
private def q254xRead10 : Source := (Grid.aux81664.dphi.slice 171 1)
private theorem q254xRead10Ok : q254xRead10.Valid 1 Sample.dphi :=
  (Grid.certified81664.dphi.slice (i:=171) (m:=1) (by decide +kernel))
private def q254xRead11 : Source := (Grid.aux81664.dphi.slice 172 1)
private theorem q254xRead11Ok : q254xRead11.Valid 1 Sample.dphi :=
  (Grid.certified81664.dphi.slice (i:=172) (m:=1) (by decide +kernel))
private def q254xRead12 : Source := (Grid.aux81920.phi.slice 70 1)
private theorem q254xRead12Ok : q254xRead12.Valid 1 Sample.phi :=
  (Grid.certified81920.phi.slice (i:=70) (m:=1) (by decide +kernel))
private def q254xRead13 : Source := (Grid.aux81920.dphi.slice 70 1)
private theorem q254xRead13Ok : q254xRead13.Valid 1 Sample.dphi :=
  (Grid.certified81920.dphi.slice (i:=70) (m:=1) (by decide +kernel))
private def q254xRead14 : Source := (Grid.aux81920.dphi.slice 71 1)
private theorem q254xRead14Ok : q254xRead14.Valid 1 Sample.dphi :=
  (Grid.certified81920.dphi.slice (i:=71) (m:=1) (by decide +kernel))
private def q254xRead15 : Source := (Grid.aux81664.sinc.slice 171 1)
private theorem q254xRead15Ok : q254xRead15.Valid 1 Sample.sinc :=
  (Grid.certified81664.sinc.slice (i:=171) (m:=1) (by decide +kernel))
private def q254xRead16 : Source := (Grid.aux81920.sinc.slice 71 1)
private theorem q254xRead16Ok : q254xRead16.Valid 1 Sample.sinc :=
  (Grid.certified81920.sinc.slice (i:=71) (m:=1) (by decide +kernel))
private def q254xRead17 : Source := (Grid.aux81664.th.slice 171 1)
private theorem q254xRead17Ok : q254xRead17.Valid 1 Sample.th :=
  (Grid.certified81664.th.slice (i:=171) (m:=1) (by decide +kernel))
private def q254xRead18 : Source := (Grid.aux81920.th.slice 71 1)
private theorem q254xRead18Ok : q254xRead18.Valid 1 Sample.th :=
  (Grid.certified81920.th.slice (i:=71) (m:=1) (by decide +kernel))
def q254xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400001b22d0e560,true⟩,⟨0x04000023d70a3d71,true⟩⟩,⟨⟨0x0400bc7c00000000,true⟩,⟨0x040177f800000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q254xContract : ContractData := ⟨⟨q254xRead1,q254xRead2⟩,⟨⟨0x0400000e50000000,true⟩,⟨q254xRead3,q254xRead4⟩⟩,⟨⟨0x040000fba0000000,true⟩,⟨q254xRead5,q254xRead6⟩⟩,⟨0x040007249249247f,0x0400096f1826a451⟩,⟨q254xRead7,q254xRead8⟩,⟨⟨q254xRead9,⟨q254xRead10,q254xRead11⟩⟩,⟨q254xRead12,⟨q254xRead13,q254xRead14⟩⟩⟩,⟨q254xRead15,q254xRead16⟩,⟨q254xRead17,q254xRead18⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400039249249233,0x040006ef563b850e⟩,⟨0x040000015b0b5430,0x040000015bb32d3a⟩,⟨0x0400000000000000,true⟩,⟨0x040003130ac33787,true⟩⟩⟩
theorem q254xContractValid : q254xContract.Valid 1 := ⟨⟨q254xRead1Ok,q254xRead2Ok⟩,⟨q254xRead3Ok,q254xRead4Ok⟩,⟨q254xRead5Ok,q254xRead6Ok⟩,⟨q254xRead7Ok,q254xRead8Ok⟩,⟨⟨q254xRead9Ok,⟨q254xRead10Ok,q254xRead11Ok⟩⟩,⟨q254xRead12Ok,⟨q254xRead13Ok,q254xRead14Ok⟩⟩⟩,⟨q254xRead15Ok,q254xRead16Ok⟩,⟨q254xRead17Ok,q254xRead18Ok⟩⟩
theorem q254xCheck : Wide.empty q254xContract 1 .long q254xInput = true := by decide +kernel
theorem q254xDone  : Solved pMidNine .long 1 1 q254xInput := Wide.empty_correct q254xContractValid q254xCheck
end FreeOrder.FullInfo.Packed.GenRawNineLong
