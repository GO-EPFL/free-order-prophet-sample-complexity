import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q250xRead1 : Source := (Grid.page0.discount.slice 0 1)
private theorem q250xRead1Ok : q250xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q250xRead2 : Source := (Grid.page49152.discount.slice 0 1)
private theorem q250xRead2Ok : q250xRead2.Valid 1 Sample.v :=
  (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q250xRead3 : Source := (Grid.page0.discount.slice 1 1)
private theorem q250xRead3Ok : q250xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q250xRead4 : Source := (Grid.aux0.phi.slice 0 1)
private theorem q250xRead4Ok : q250xRead4.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q250xRead5 : Source := (Grid.aux0.dphi.slice 0 1)
private theorem q250xRead5Ok : q250xRead5.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q250xRead6 : Source := (Grid.aux0.dphi.slice 1 1)
private theorem q250xRead6Ok : q250xRead6.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q250xRead7 : Source := (Grid.aux1792.phi.slice 174 1)
private theorem q250xRead7Ok : q250xRead7.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel))
private def q250xRead8 : Source := (Grid.aux1792.dphi.slice 174 1)
private theorem q250xRead8Ok : q250xRead8.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel))
private def q250xRead9 : Source := (Grid.aux1792.dphi.slice 175 1)
private theorem q250xRead9Ok : q250xRead9.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel))
private def q250xRead10 : Source := (Grid.aux0.sinc.slice 0 1)
private theorem q250xRead10Ok : q250xRead10.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel))
private def q250xRead11 : Source := (Grid.aux1792.sinc.slice 175 1)
private theorem q250xRead11Ok : q250xRead11.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=175) (m:=1) (by decide +kernel))
private def q250xRead12 : Source := (Grid.aux0.th.slice 0 1)
private theorem q250xRead12Ok : q250xRead12.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel))
private def q250xRead13 : Source := (Grid.aux1792.th.slice 175 1)
private theorem q250xRead13Ok : q250xRead13.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=175) (m:=1) (by decide +kernel))
def q250xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x040000ffffffffd7,true⟩⟩⟩
def q250xContract : ContractData := ⟨⟨q250xRead1,q250xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q250xRead1,q250xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q250xRead1,q250xRead3⟩⟩,⟨0x0400021555555553,0x040003555555555f⟩,⟨q250xRead1,q250xRead2⟩,⟨⟨q250xRead4,⟨q250xRead5,q250xRead6⟩⟩,⟨q250xRead7,⟨q250xRead8,q250xRead9⟩⟩⟩,⟨q250xRead10,q250xRead11⟩,⟨q250xRead12,q250xRead13⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400010aaaaaaaa8,0x0400035553fdb9fa⟩,⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040000b504f333f9,true⟩⟩⟩
theorem q250xContractValid : q250xContract.Valid 1 := ⟨⟨q250xRead1Ok,q250xRead2Ok⟩,⟨q250xRead1Ok,q250xRead3Ok⟩,⟨q250xRead1Ok,q250xRead3Ok⟩,⟨q250xRead1Ok,q250xRead2Ok⟩,⟨⟨q250xRead4Ok,⟨q250xRead5Ok,q250xRead6Ok⟩⟩,⟨q250xRead7Ok,⟨q250xRead8Ok,q250xRead9Ok⟩⟩⟩,⟨q250xRead10Ok,q250xRead11Ok⟩,⟨q250xRead12Ok,q250xRead13Ok⟩⟩
def q250xLeft : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400060000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x040000ffff98ead0,true⟩⟩⟩
def q250xRight : Cubes := ⟨⟨⟨0x0400060000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x040000ffff98ead0,true⟩⟩⟩
theorem q250xCheck : q250xContract.branchTo 1 .small q250xInput .r ⟨0x0400010000000000,true⟩ ⟨0x0400004e56041896,true⟩ q250xLeft q250xRight = true := by decide +kernel
theorem q250xDone (hl : Solved p12 .small 88 1 q250xLeft) (hr : Solved p12 .small 88 1 q250xRight) : Solved p12 .small 89 1 q250xInput := q250xContractValid.branchTo q250xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
