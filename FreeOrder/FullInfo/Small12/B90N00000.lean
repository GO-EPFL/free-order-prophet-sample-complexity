import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q254xRead1 : Source := (Grid.page0.discount.slice 0 1)
private theorem q254xRead1Ok : q254xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q254xRead2 : Source := (Grid.page98304.discount.slice 0 1)
private theorem q254xRead2Ok : q254xRead2.Valid 1 Sample.v :=
  (Grid.verified98304.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q254xRead3 : Source := (Grid.page0.discount.slice 1 1)
private theorem q254xRead3Ok : q254xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q254xRead4 : Source := (Grid.aux0.phi.slice 0 1)
private theorem q254xRead4Ok : q254xRead4.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q254xRead5 : Source := (Grid.aux0.dphi.slice 0 1)
private theorem q254xRead5Ok : q254xRead5.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q254xRead6 : Source := (Grid.aux0.dphi.slice 1 1)
private theorem q254xRead6Ok : q254xRead6.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q254xRead7 : Source := (Grid.aux1792.phi.slice 174 1)
private theorem q254xRead7Ok : q254xRead7.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel))
private def q254xRead8 : Source := (Grid.aux1792.dphi.slice 174 1)
private theorem q254xRead8Ok : q254xRead8.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel))
private def q254xRead9 : Source := (Grid.aux1792.dphi.slice 175 1)
private theorem q254xRead9Ok : q254xRead9.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel))
private def q254xRead10 : Source := (Grid.aux0.sinc.slice 0 1)
private theorem q254xRead10Ok : q254xRead10.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel))
private def q254xRead11 : Source := (Grid.aux1792.sinc.slice 175 1)
private theorem q254xRead11Ok : q254xRead11.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=175) (m:=1) (by decide +kernel))
private def q254xRead12 : Source := (Grid.aux0.th.slice 0 1)
private theorem q254xRead12Ok : q254xRead12.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel))
private def q254xRead13 : Source := (Grid.aux1792.th.slice 175 1)
private theorem q254xRead13Ok : q254xRead13.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=175) (m:=1) (by decide +kernel))
def q254xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q254xContract : ContractData := ⟨⟨q254xRead1,q254xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q254xRead1,q254xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q254xRead1,q254xRead3⟩⟩,⟨0x0400021555555553,0x040003555555555f⟩,⟨q254xRead1,q254xRead2⟩,⟨⟨q254xRead4,⟨q254xRead5,q254xRead6⟩⟩,⟨q254xRead7,⟨q254xRead8,q254xRead9⟩⟩⟩,⟨q254xRead10,q254xRead11⟩,⟨q254xRead12,q254xRead13⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400010aaaaaaaa8,0x04000355555554d9⟩,⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040000b504f333f9,true⟩⟩⟩
theorem q254xContractValid : q254xContract.Valid 1 := ⟨⟨q254xRead1Ok,q254xRead2Ok⟩,⟨q254xRead1Ok,q254xRead3Ok⟩,⟨q254xRead1Ok,q254xRead3Ok⟩,⟨q254xRead1Ok,q254xRead2Ok⟩,⟨⟨q254xRead4Ok,⟨q254xRead5Ok,q254xRead6Ok⟩⟩,⟨q254xRead7Ok,⟨q254xRead8Ok,q254xRead9Ok⟩⟩⟩,⟨q254xRead10Ok,q254xRead11Ok⟩,⟨q254xRead12Ok,q254xRead13Ok⟩⟩
def q254xLeft : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x040000ffffffffd7,true⟩⟩⟩
def q254xRight : Cubes := ⟨⟨⟨0x04000c0000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x040000ffffffffd7,true⟩⟩⟩
theorem q254xCheck : q254xContract.branchTo 1 .small q254xInput .r ⟨0x0400010000000000,true⟩ ⟨0x0400004e56041896,true⟩ q254xLeft q254xRight = true := by decide +kernel
theorem q254xDone (hl : Solved p12 .small 89 1 q254xLeft) (hr : Solved p12 .small 89 1 q254xRight) : Solved p12 .small 90 1 q254xInput := q254xContractValid.branchTo q254xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
