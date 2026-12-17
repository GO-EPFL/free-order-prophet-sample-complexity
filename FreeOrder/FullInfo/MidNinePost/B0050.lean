import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidNinePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q50xRead1 : Source := (Grid.page12288.discount.slice 0 1)
private theorem q50xRead1Ok : q50xRead1.Valid 1 Sample.v :=
  (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q50xRead2 : Source := (Grid.page12800.discount.slice 256 1)
private theorem q50xRead2Ok : q50xRead2.Valid 1 Sample.v :=
  (Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q50xRead3 : Source := (Grid.page0.discount.slice 263 1)
private theorem q50xRead3Ok : q50xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=263) (m:=1) (by decide +kernel))
private def q50xRead4 : Source := (Grid.page0.discount.slice 264 1)
private theorem q50xRead4Ok : q50xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=264) (m:=1) (by decide +kernel))
private def q50xRead5 : Source := (Grid.page3584.discount.slice 406 1)
private theorem q50xRead5Ok : q50xRead5.Valid 1 Sample.v :=
  (Grid.verified3584.1.slice (i:=406) (m:=1) (by decide +kernel))
private def q50xRead6 : Source := (Grid.page3584.discount.slice 407 1)
private theorem q50xRead6Ok : q50xRead6.Valid 1 Sample.v :=
  (Grid.verified3584.1.slice (i:=407) (m:=1) (by decide +kernel))
private def q50xRead7 : Source := (Grid.page3072.discount.slice 150 1)
private theorem q50xRead7Ok : q50xRead7.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=150) (m:=1) (by decide +kernel))
private def q50xRead8 : Source := (Grid.aux8960.phi.slice 106 1)
private theorem q50xRead8Ok : q50xRead8.Valid 1 Sample.phi :=
  (Grid.certified8960.phi.slice (i:=106) (m:=1) (by decide +kernel))
private def q50xRead9 : Source := (Grid.aux8960.dphi.slice 106 1)
private theorem q50xRead9Ok : q50xRead9.Valid 1 Sample.dphi :=
  (Grid.certified8960.dphi.slice (i:=106) (m:=1) (by decide +kernel))
private def q50xRead10 : Source := (Grid.aux8960.dphi.slice 107 1)
private theorem q50xRead10Ok : q50xRead10.Valid 1 Sample.dphi :=
  (Grid.certified8960.dphi.slice (i:=107) (m:=1) (by decide +kernel))
private def q50xRead11 : Source := (Grid.aux8960.sinc.slice 106 1)
private theorem q50xRead11Ok : q50xRead11.Valid 1 Sample.sinc :=
  (Grid.certified8960.sinc.slice (i:=106) (m:=1) (by decide +kernel))
private def q50xRead12 : Source := (Grid.aux8960.sinc.slice 107 1)
private theorem q50xRead12Ok : q50xRead12.Valid 1 Sample.sinc :=
  (Grid.certified8960.sinc.slice (i:=107) (m:=1) (by decide +kernel))
private def q50xRead13 : Source := (Grid.aux8960.th.slice 106 1)
private theorem q50xRead13Ok : q50xRead13.Valid 1 Sample.th :=
  (Grid.certified8960.th.slice (i:=106) (m:=1) (by decide +kernel))
private def q50xRead14 : Source := (Grid.aux8960.th.slice 107 1)
private theorem q50xRead14Ok : q50xRead14.Valid 1 Sample.th :=
  (Grid.certified8960.th.slice (i:=107) (m:=1) (by decide +kernel))
def q50xInput : Cubes := ⟨⟨⟨0x0400030000000000,true⟩,⟨0x0400033000000000,true⟩⟩,⟨⟨0x0400001f7ced9168,true⟩,⟨0x04000023d70a3d71,true⟩⟩,⟨⟨0x0400121f2d487418,true⟩,⟨0x040014e184d48772,true⟩⟩,⟨⟨0x0400018562eee962,true⟩,⟨0x04000218c81583ee,true⟩⟩⟩
def q50xContract : ContractData := ⟨⟨q50xRead1,q50xRead2⟩,⟨⟨0x0400001070000000,true⟩,⟨q50xRead3,q50xRead4⟩⟩,⟨⟨0x040000f960000000,true⟩,⟨q50xRead5,q50xRead6⟩⟩,⟨0x040007249249247f,0x040008214d0214ee⟩,⟨q50xRead7,q50xRead5⟩,⟨⟨q50xRead8,⟨q50xRead9,q50xRead10⟩⟩,⟨q50xRead8,⟨q50xRead9,q50xRead10⟩⟩⟩,⟨q50xRead11,q50xRead12⟩,⟨q50xRead13,q50xRead14⟩,⟨⟨0x0400012a8cfec78f,0x04000142f9e37ae9⟩,⟨0x040004e86bd4aaee,0x040005e6e65bf6d2⟩,⟨0x0400000e39e91a1a,0x0400000e206bbc8b⟩,⟨0x0400000000000000,true⟩,⟨0x040002905b794db1,true⟩⟩⟩
theorem q50xContractValid : q50xContract.Valid 1 := ⟨⟨q50xRead1Ok,q50xRead2Ok⟩,⟨q50xRead3Ok,q50xRead4Ok⟩,⟨q50xRead5Ok,q50xRead6Ok⟩,⟨q50xRead7Ok,q50xRead5Ok⟩,⟨⟨q50xRead8Ok,⟨q50xRead9Ok,q50xRead10Ok⟩⟩,⟨q50xRead8Ok,⟨q50xRead9Ok,q50xRead10Ok⟩⟩⟩,⟨q50xRead11Ok,q50xRead12Ok⟩,⟨q50xRead13Ok,q50xRead14Ok⟩⟩
theorem q50xCheck : Quick.ContractData.empty q50xContract 1 .post q50xInput = true := by decide +kernel
theorem q50xDone  : Solved pMidNine .post 1 1 q50xInput := Quick.empty q50xContractValid q50xCheck
end FreeOrder.FullInfo.Packed.GenMidNinePost
