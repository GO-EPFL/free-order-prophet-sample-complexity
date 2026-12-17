import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q232xRead1 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page3072.discount.slice 0 1))
private theorem q232xRead1Ok : q232xRead1.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q232xRead2 : Source := ((Grid.page3072.discount.slice 0 1).append 1 (Grid.page6144.discount.slice 0 1))
private theorem q232xRead2Ok : q232xRead2.Valid 2 Sample.v :=
  ((Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q232xRead3 : Source := (Grid.page0.discount.pull 2 0x14600)
private theorem q232xRead3Ok : q232xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x14600)
private def q232xRead4 : Source := (Grid.page0.discount.pull 2 0x14801)
private theorem q232xRead4Ok : q232xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x14801)
private def q232xRead5 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.slice 209 1))
private theorem q232xRead5Ok : q232xRead5.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=209) (m:=1) (by decide +kernel)))
private def q232xRead6 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page512.discount.slice 210 1))
private theorem q232xRead6Ok : q232xRead6.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=210) (m:=1) (by decide +kernel)))
private def q232xRead7 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page1024.discount.slice 81 1))
private theorem q232xRead7Ok : q232xRead7.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q232xRead8 : Source := ((Grid.page3072.discount.slice 0 1).append 1 (Grid.page5632.discount.slice 349 1))
private theorem q232xRead8Ok : q232xRead8.Valid 2 Sample.v :=
  ((Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified5632.1.slice (i:=349) (m:=1) (by decide +kernel)))
private def q232xRead9 : Source := (Grid.aux0.phi.pull 2 0x14600)
private theorem q232xRead9Ok : q232xRead9.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x14600 (by decide +kernel))
private def q232xRead10 : Source := (Grid.aux0.dphi.pull 2 0x14600)
private theorem q232xRead10Ok : q232xRead10.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x14600 (by decide +kernel))
private def q232xRead11 : Source := (Grid.aux0.dphi.pull 2 0x14801)
private theorem q232xRead11Ok : q232xRead11.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x14801 (by decide +kernel))
private def q232xRead12 : Source := (Grid.aux1792.phi.pull 2 0x15cae)
private theorem q232xRead12Ok : q232xRead12.Valid 2 Sample.phi :=
  (Grid.certified1792.phi.short 2 0x15cae (by decide +kernel))
private def q232xRead13 : Source := (Grid.aux1792.dphi.pull 2 0x15cae)
private theorem q232xRead13Ok : q232xRead13.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15cae (by decide +kernel))
private def q232xRead14 : Source := (Grid.aux1792.dphi.pull 2 0x15eaf)
private theorem q232xRead14Ok : q232xRead14.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15eaf (by decide +kernel))
private def q232xRead15 : Source := (Grid.aux0.sinc.pull 2 0x14600)
private theorem q232xRead15Ok : q232xRead15.Valid 2 Sample.sinc :=
  (Grid.certified0.sinc.short 2 0x14600 (by decide +kernel))
private def q232xRead16 : Source := (Grid.aux1792.sinc.pull 2 0x15eaf)
private theorem q232xRead16Ok : q232xRead16.Valid 2 Sample.sinc :=
  (Grid.certified1792.sinc.short 2 0x15eaf (by decide +kernel))
private def q232xRead17 : Source := (Grid.aux0.th.pull 2 0x14600)
private theorem q232xRead17Ok : q232xRead17.Valid 2 Sample.th :=
  (Grid.certified0.th.short 2 0x14600 (by decide +kernel))
private def q232xRead18 : Source := (Grid.aux1792.th.pull 2 0x15eaf)
private theorem q232xRead18Ok : q232xRead18.Valid 2 Sample.th :=
  (Grid.certified1792.th.short 2 0x15eaf (by decide +kernel))
def q232xInput : Cubes := ⟨⟨⟨0x040000c00000000000000000000000000400000000000000,true⟩,⟨0x04000180000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000c6e0f123f10000000000000000040000c6e0f123f1,true⟩⟩⟩
def q232xContract : ContractData := ⟨⟨q232xRead1,q232xRead2⟩,⟨⟨0x0400000a3000000000000000000000000400000000000000,true⟩,⟨q232xRead3,q232xRead4⟩⟩,⟨⟨0x0400002d1000000000000000000000000400000000000000,true⟩,⟨q232xRead5,q232xRead6⟩⟩,⟨0x040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f⟩,⟨q232xRead7,q232xRead8⟩,⟨⟨q232xRead9,⟨q232xRead10,q232xRead11⟩⟩,⟨q232xRead12,⟨q232xRead13,q232xRead14⟩⟩⟩,⟨q232xRead15,q232xRead16⟩,⟨q232xRead17,q232xRead18⟩,⟨⟨0x0400010e967af69d00000000000000000400010000000000,0x0400026589d9d03900000000000000000400010000000000⟩,⟨0x0400012e7315a0ea00000000000000000400010aaaaaaaa8,0x040002b488deabff00000000000000000400024390d9da5c⟩,⟨0x040001000000000000000000000000000400010000000000,0x04000c0fd4c745bc00000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000b501e48b900000000000000000040000b504f333f9,true⟩⟩⟩
theorem q232xContractValid : q232xContract.Valid 2 := ⟨⟨q232xRead1Ok,q232xRead2Ok⟩,⟨q232xRead3Ok,q232xRead4Ok⟩,⟨q232xRead5Ok,q232xRead6Ok⟩,⟨q232xRead7Ok,q232xRead8Ok⟩,⟨⟨q232xRead9Ok,⟨q232xRead10Ok,q232xRead11Ok⟩⟩,⟨q232xRead12Ok,⟨q232xRead13Ok,q232xRead14Ok⟩⟩⟩,⟨q232xRead15Ok,q232xRead16Ok⟩,⟨q232xRead17Ok,q232xRead18Ok⟩⟩
def q232xLeft : Cubes := ⟨⟨⟨0x040000c00000000000000000000000000400000000000000,true⟩,⟨0x04000180000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000153955555500000000000000000400000000000000,true⟩,⟨0x0400008a9caaaaaa00000000000000000400008000000000,true⟩⟩,⟨⟨0x0400000126dc1bd800000000000000000400000000000000,true⟩,⟨0x040000c1da11b61a00000000000000000400008712fc59ca,true⟩⟩⟩
def q232xRight : Cubes := ⟨⟨⟨0x040000c00000000000000000000000000400000000000000,true⟩,⟨0x04000180000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400008a9caaaaaa00000000000000000400008000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x0400000126dc1bd800000000000000000400000000000000,true⟩,⟨0x040000c1da11b61a00000000000000000400008712fc59ca,true⟩⟩⟩
theorem q232xCheck : q232xContract.branchTo 2 .small q232xInput .k ⟨0x040000eac6aaaaab00000000000000000400010000000000,true⟩ ⟨0x0400004e5604189600000000000000000400004e56041896,true⟩ q232xLeft q232xRight = true := by decide +kernel
theorem q232xDone (hl : Solved p12 .small 84 2 q232xLeft) (hr : Solved p12 .small 84 2 q232xRight) : Solved p12 .small 85 2 q232xInput := q232xContractValid.branchTo q232xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
