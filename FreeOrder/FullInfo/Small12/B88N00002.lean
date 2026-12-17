import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q248xRead1 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page24576.discount.slice 0 1))
private theorem q248xRead1Ok : q248xRead1.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q248xRead2 : Source := ((Grid.page24576.discount.slice 0 1).append 1 (Grid.page49152.discount.slice 0 1))
private theorem q248xRead2Ok : q248xRead2.Valid 2 Sample.v :=
  ((Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q248xRead3 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.slice 218 1))
private theorem q248xRead3Ok : q248xRead3.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=218) (m:=1) (by decide +kernel)))
private def q248xRead4 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page512.discount.slice 219 1))
private theorem q248xRead4Ok : q248xRead4.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=219) (m:=1) (by decide +kernel)))
private def q248xRead5 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page1024.discount.slice 479 1))
private theorem q248xRead5Ok : q248xRead5.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=479) (m:=1) (by decide +kernel)))
private def q248xRead6 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page1024.discount.slice 480 1))
private theorem q248xRead6Ok : q248xRead6.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=480) (m:=1) (by decide +kernel)))
private def q248xRead7 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page22528.discount.slice 81 1))
private theorem q248xRead7Ok : q248xRead7.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified22528.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q248xRead8 : Source := ((Grid.page24576.discount.slice 0 1).append 1 (Grid.page48128.discount.slice 294 1))
private theorem q248xRead8Ok : q248xRead8.Valid 2 Sample.v :=
  ((Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified48128.1.slice (i:=294) (m:=1) (by decide +kernel)))
private def q248xRead9 : Source := ((Grid.aux0.phi.slice 0 1).append 1 (Grid.aux512.phi.slice 218 1))
private theorem q248xRead9Ok : q248xRead9.Valid 2 Sample.phi :=
  ((Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.slice (i:=218) (m:=1) (by decide +kernel)))
private def q248xRead10 : Source := ((Grid.aux0.dphi.slice 0 1).append 1 (Grid.aux512.dphi.slice 218 1))
private theorem q248xRead10Ok : q248xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=218) (m:=1) (by decide +kernel)))
private def q248xRead11 : Source := ((Grid.aux0.dphi.slice 1 1).append 1 (Grid.aux512.dphi.slice 219 1))
private theorem q248xRead11Ok : q248xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=219) (m:=1) (by decide +kernel)))
private def q248xRead12 : Source := (Grid.aux1792.phi.pull 2 0x15cae)
private theorem q248xRead12Ok : q248xRead12.Valid 2 Sample.phi :=
  (Grid.certified1792.phi.short 2 0x15cae (by decide +kernel))
private def q248xRead13 : Source := (Grid.aux1792.dphi.pull 2 0x15cae)
private theorem q248xRead13Ok : q248xRead13.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15cae (by decide +kernel))
private def q248xRead14 : Source := (Grid.aux1792.dphi.pull 2 0x15eaf)
private theorem q248xRead14Ok : q248xRead14.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15eaf (by decide +kernel))
private def q248xRead15 : Source := ((Grid.aux0.sinc.slice 0 1).append 1 (Grid.aux512.sinc.slice 218 1))
private theorem q248xRead15Ok : q248xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=218) (m:=1) (by decide +kernel)))
private def q248xRead16 : Source := (Grid.aux1792.sinc.pull 2 0x15eaf)
private theorem q248xRead16Ok : q248xRead16.Valid 2 Sample.sinc :=
  (Grid.certified1792.sinc.short 2 0x15eaf (by decide +kernel))
private def q248xRead17 : Source := ((Grid.aux0.th.slice 0 1).append 1 (Grid.aux512.th.slice 218 1))
private theorem q248xRead17Ok : q248xRead17.Valid 2 Sample.th :=
  ((Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.th.slice (i:=218) (m:=1) (by decide +kernel)))
private def q248xRead18 : Source := (Grid.aux1792.th.pull 2 0x15eaf)
private theorem q248xRead18Ok : q248xRead18.Valid 2 Sample.th :=
  (Grid.certified1792.th.short 2 0x15eaf (by decide +kernel))
def q248xInput : Cubes := ⟨⟨⟨0x040006000000000000000000000000000400000000000000,true⟩,⟨0x04000c000000000000000000000000000400060000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000ffff98ead00000000000000000040000ffff98ead0,true⟩⟩⟩
def q248xContract : ContractData := ⟨⟨q248xRead1,q248xRead2⟩,⟨⟨0x0400002da000000000000000000000000400000000000000,true⟩,⟨q248xRead3,q248xRead4⟩⟩,⟨⟨0x0400005df000000000000000000000000400000000000000,true⟩,⟨q248xRead5,q248xRead6⟩⟩,⟨0x040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f⟩,⟨q248xRead7,q248xRead8⟩,⟨⟨q248xRead9,⟨q248xRead10,q248xRead11⟩⟩,⟨q248xRead12,⟨q248xRead13,q248xRead14⟩⟩⟩,⟨q248xRead15,q248xRead16⟩,⟨q248xRead17,q248xRead18⟩,⟨⟨0x040001000000003b00000000000000000400010000000000,0x04000100010d39ae00000000000000000400010000000000⟩,⟨0x0400012138f7ddc200000000000000000400010aaaaaaaa8,0x040001d09b3b1702000000000000000004000353392e3a86⟩,⟨0x040001000000000000000000000000000400010000000000,0x040002b179815c5e00000000000000000400010000000000⟩,⟨0x040000d62fca9bba00000000000000000400000000000000,true⟩,⟨0x040000b4c7c5e60f0000000000000000040000b504f333f9,true⟩⟩⟩
theorem q248xContractValid : q248xContract.Valid 2 := ⟨⟨q248xRead1Ok,q248xRead2Ok⟩,⟨q248xRead3Ok,q248xRead4Ok⟩,⟨q248xRead5Ok,q248xRead6Ok⟩,⟨q248xRead7Ok,q248xRead8Ok⟩,⟨⟨q248xRead9Ok,⟨q248xRead10Ok,q248xRead11Ok⟩⟩,⟨q248xRead12Ok,⟨q248xRead13Ok,q248xRead14Ok⟩⟩⟩,⟨q248xRead15Ok,q248xRead16Ok⟩,⟨q248xRead17Ok,q248xRead18Ok⟩⟩
def q248xLeft : Cubes := ⟨⟨⟨0x040006000000000000000000000000000400000000000000,true⟩,⟨0x040009000000000000000000000000000400030000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400005f0d55555400000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000056c31dd2bf00000000000000000400000000000000,true⟩,⟨0x040000ea7b9d5ca20000000000000000040000ff5d8d70ce,true⟩⟩⟩
def q248xRight : Cubes := ⟨⟨⟨0x040009000000000000000000000000000400030000000000,true⟩,⟨0x04000c000000000000000000000000000400060000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400005f0d55555400000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000056c31dd2bf00000000000000000400000000000000,true⟩,⟨0x040000ea7b9d5ca20000000000000000040000ff5d8d70ce,true⟩⟩⟩
theorem q248xCheck : q248xContract.branchTo 2 .small q248xInput .r ⟨0x040000a0f2aaaaac00000000000000000400010000000000,true⟩ ⟨0x0400004e5604189600000000000000000400004e56041896,true⟩ q248xLeft q248xRight = true := by decide +kernel
theorem q248xDone (hl : Solved p12 .small 87 2 q248xLeft) (hr : Solved p12 .small 87 2 q248xRight) : Solved p12 .small 88 2 q248xInput := q248xContractValid.branchTo q248xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
