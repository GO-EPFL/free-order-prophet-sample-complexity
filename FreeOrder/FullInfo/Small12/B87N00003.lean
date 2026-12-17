import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q243xRead1 : Source := (((Grid.page0.discount.slice 0 1).append 1 (Grid.page12288.discount.slice 0 1)).append 2 (Grid.page24576.discount.slice 0 1))
private theorem q243xRead1Ok : q243xRead1.Valid 3 Sample.v :=
  (((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q243xRead2 : Source := (((Grid.page12288.discount.slice 0 1).append 1 (Grid.page24576.discount.slice 0 1)).append 2 (Grid.page36864.discount.slice 0 1))
private theorem q243xRead2Ok : q243xRead2.Valid 3 Sample.v :=
  (((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified36864.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q243xRead3 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.pull 2 0x1b4d3))
private theorem q243xRead3Ok : q243xRead3.Valid 3 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 2 0x1b4d3))
private def q243xRead4 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page512.discount.pull 2 0x1b6d4))
private theorem q243xRead4Ok : q243xRead4.Valid 3 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 2 0x1b6d4))
private def q243xRead5 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page1024.discount.pull 2 0x3bfd4))
private theorem q243xRead5Ok : q243xRead5.Valid 3 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 2 0x3bfd4))
private def q243xRead6 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page1024.discount.pull 2 0x3c1d5))
private theorem q243xRead6Ok : q243xRead6.Valid 3 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 2 0x3c1d5))
private def q243xRead7 : Source := (((Grid.page0.discount.slice 0 1).append 1 (Grid.page10240.discount.slice 81 1)).append 2 (Grid.page22528.discount.slice 81 1))
private theorem q243xRead7Ok : q243xRead7.Valid 3 Sample.v :=
  (((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified10240.1.slice (i:=81) (m:=1) (by decide +kernel))).append (Grid.verified22528.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q243xRead8 : Source := (((Grid.page12288.discount.slice 0 1).append 1 (Grid.page23552.discount.slice 301 1)).append 2 (Grid.page35840.discount.slice 294 1))
private theorem q243xRead8Ok : q243xRead8.Valid 3 Sample.v :=
  (((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified23552.1.slice (i:=301) (m:=1) (by decide +kernel))).append (Grid.verified35840.1.slice (i:=294) (m:=1) (by decide +kernel)))
private def q243xRead9 : Source := ((Grid.aux0.phi.slice 0 1).append 1 (Grid.aux512.phi.pull 2 0x1b4d3))
private theorem q243xRead9Ok : q243xRead9.Valid 3 Sample.phi :=
  ((Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.short 2 0x1b4d3 (by decide +kernel)))
private def q243xRead10 : Source := ((Grid.aux0.dphi.slice 0 1).append 1 (Grid.aux512.dphi.pull 2 0x1b4d3))
private theorem q243xRead10Ok : q243xRead10.Valid 3 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 2 0x1b4d3 (by decide +kernel)))
private def q243xRead11 : Source := ((Grid.aux0.dphi.slice 1 1).append 1 (Grid.aux512.dphi.pull 2 0x1b6d4))
private theorem q243xRead11Ok : q243xRead11.Valid 3 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 2 0x1b6d4 (by decide +kernel)))
private def q243xRead12 : Source := (Grid.aux1792.phi.pull 3 0x2b95cae)
private theorem q243xRead12Ok : q243xRead12.Valid 3 Sample.phi :=
  (Grid.certified1792.phi.short 3 0x2b95cae (by decide +kernel))
private def q243xRead13 : Source := (Grid.aux1792.dphi.pull 3 0x2b95cae)
private theorem q243xRead13Ok : q243xRead13.Valid 3 Sample.dphi :=
  (Grid.certified1792.dphi.short 3 0x2b95cae (by decide +kernel))
private def q243xRead14 : Source := (Grid.aux1792.dphi.pull 3 0x2bd5eaf)
private theorem q243xRead14Ok : q243xRead14.Valid 3 Sample.dphi :=
  (Grid.certified1792.dphi.short 3 0x2bd5eaf (by decide +kernel))
private def q243xRead15 : Source := ((Grid.aux0.sinc.slice 0 1).append 1 (Grid.aux512.sinc.pull 2 0x1b4d3))
private theorem q243xRead15Ok : q243xRead15.Valid 3 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.short 2 0x1b4d3 (by decide +kernel)))
private def q243xRead16 : Source := (Grid.aux1792.sinc.pull 3 0x2bd5eaf)
private theorem q243xRead16Ok : q243xRead16.Valid 3 Sample.sinc :=
  (Grid.certified1792.sinc.short 3 0x2bd5eaf (by decide +kernel))
private def q243xRead17 : Source := ((Grid.aux0.th.slice 0 1).append 1 (Grid.aux512.th.pull 2 0x1b4d3))
private theorem q243xRead17Ok : q243xRead17.Valid 3 Sample.th :=
  ((Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.th.short 2 0x1b4d3 (by decide +kernel)))
private def q243xRead18 : Source := (Grid.aux1792.th.pull 3 0x2bd5eaf)
private theorem q243xRead18Ok : q243xRead18.Valid 3 Sample.th :=
  (Grid.certified1792.th.short 3 0x2bd5eaf (by decide +kernel))
def q243xInput : Cubes := ⟨⟨⟨0x04000600000000000000000000000000040003000000000000000000000000000400000000000000,true⟩,⟨0x04000900000000000000000000000000040006000000000000000000000000000400030000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400005f0d5555540000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000056c31dd2bf0000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040000ea7b9d5ca20000000000000000040000ff5d8d70ce0000000000000000040000ff5d8d70ce,true⟩⟩⟩
def q243xContract : ContractData := ⟨⟨q243xRead1,q243xRead2⟩,⟨⟨0x0400002da000000000000000000000000400002d3000000000000000000000000400000000000000,true⟩,⟨q243xRead3,q243xRead4⟩⟩,⟨⟨0x0400005df000000000000000000000000400005d4000000000000000000000000400000000000000,true⟩,⟨q243xRead5,q243xRead6⟩⟩,⟨0x04000215555555530000000000000000040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f⟩,⟨q243xRead7,q243xRead8⟩,⟨⟨q243xRead9,⟨q243xRead10,q243xRead11⟩⟩,⟨q243xRead12,⟨q243xRead13,q243xRead14⟩⟩⟩,⟨q243xRead15,q243xRead16⟩,⟨q243xRead17,q243xRead18⟩,⟨⟨0x0400010000005d6c0000000000000000040001000092b9e900000000000000000400010000000000,0x04000100010d39ae000000000000000004000101ab072fca00000000000000000400010000000000⟩,⟨0x0400012138f7ddc200000000000000000400010c5c41e05e00000000000000000400010aaaaaaaa8,0x040001d08a9094820000000000000000040001ce8e618aa000000000000000000400032cdcfe508d⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,0x040002b179815c5e0000000000000000040002b826691e9500000000000000000400010000000000⟩,⟨0x040000d62fca9bba0000000000000000040000d6e1b339f800000000000000000400000000000000,true⟩,⟨0x040000b4c7c5e60f0000000000000000040000b4c8f013f80000000000000000040000b504f333f9,true⟩⟩⟩
theorem q243xContractValid : q243xContract.Valid 3 := ⟨⟨q243xRead1Ok,q243xRead2Ok⟩,⟨q243xRead3Ok,q243xRead4Ok⟩,⟨q243xRead5Ok,q243xRead6Ok⟩,⟨q243xRead7Ok,q243xRead8Ok⟩,⟨⟨q243xRead9Ok,⟨q243xRead10Ok,q243xRead11Ok⟩⟩,⟨q243xRead12Ok,⟨q243xRead13Ok,q243xRead14Ok⟩⟩⟩,⟨q243xRead15Ok,q243xRead16Ok⟩,⟨q243xRead17Ok,q243xRead18Ok⟩⟩
def q243xLeft : Cubes := ⟨⟨⟨0x04000600000000000000000000000000040003000000000000000000000000000400000000000000,true⟩,⟨0x04000780000000000000000000000000040004800000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400005f0d55555400000000000000000400005e23ffffff00000000000000000400000000000000,true⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000056c362f6ac00000000000000000400004ecaecf88800000000000000000400000000000000,true⟩,⟨0x040000ea73edf8c60000000000000000040000ea0b5e54200000000000000000040000f341279d29,true⟩⟩⟩
def q243xRight : Cubes := ⟨⟨⟨0x04000780000000000000000000000000040004800000000000000000000000000400018000000000,true⟩,⟨0x04000900000000000000000000000000040006000000000000000000000000000400030000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400005f0d55555400000000000000000400005e23ffffff00000000000000000400000000000000,true⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000056c362f6ac00000000000000000400004ecaecf88800000000000000000400000000000000,true⟩,⟨0x040000ea73edf8c60000000000000000040000ea0b5e54200000000000000000040000f341279d29,true⟩⟩⟩
theorem q243xCheck : q243xContract.branchTo 3 .small q243xInput .r ⟨0x040000a0f2aaaaac0000000000000000040000a1dc00000100000000000000000400010000000000,true⟩ ⟨0x0400004e5604189600000000000000000400004e5604189600000000000000000400004e56041896,true⟩ q243xLeft q243xRight = true := by decide +kernel
theorem q243xDone (hl : Solved p12 .small 86 3 q243xLeft) (hr : Solved p12 .small 86 3 q243xRight) : Solved p12 .small 87 3 q243xInput := q243xContractValid.branchTo q243xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
