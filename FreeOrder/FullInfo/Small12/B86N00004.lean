import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page14
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q238xRead1 : Source := ((((Grid.page0.discount.slice 0 1).append 1 (Grid.page6144.discount.slice 0 1)).append 2 ((Grid.page12288.discount.slice 0 1).append 1 (Grid.page18432.discount.slice 0 1))).append 4 (Grid.page24576.discount.slice 0 1))
private theorem q238xRead1Ok : q238xRead1.Valid 5 Sample.v :=
  ((((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified18432.1.slice (i:=0) (m:=1) (by decide +kernel)))).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q238xRead2 : Source := ((((Grid.page6144.discount.slice 0 1).append 1 (Grid.page12288.discount.slice 0 1)).append 2 ((Grid.page18432.discount.slice 0 1).append 1 (Grid.page24576.discount.slice 0 1))).append 4 (Grid.page30720.discount.slice 0 1))
private theorem q238xRead2Ok : q238xRead2.Valid 5 Sample.v :=
  ((((Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified18432.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)))).append (Grid.verified30720.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q238xRead3 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.pull 4 0x6d369a64d))
private theorem q238xRead3Ok : q238xRead3.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 4 0x6d369a64d))
private def q238xRead4 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page512.discount.pull 4 0x6db6da84e))
private theorem q238xRead4Ok : q238xRead4.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 4 0x6db6da84e))
private def q238xRead5 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page1024.discount.pull 4 0xeff7ba915))
private theorem q238xRead5Ok : q238xRead5.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 4 0xeff7ba915))
private def q238xRead6 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page1024.discount.pull 4 0xf077fab16))
private theorem q238xRead6Ok : q238xRead6.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 4 0xf077fab16))
private def q238xRead7 : Source := ((((Grid.page0.discount.slice 0 1).append 1 (Grid.page4096.discount.slice 81 1)).append 2 ((Grid.page10240.discount.slice 81 1).append 1 (Grid.page16384.discount.slice 81 1))).append 4 (Grid.page22528.discount.slice 81 1))
private theorem q238xRead7Ok : q238xRead7.Valid 5 Sample.v :=
  ((((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified4096.1.slice (i:=81) (m:=1) (by decide +kernel))).append ((Grid.verified10240.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified16384.1.slice (i:=81) (m:=1) (by decide +kernel)))).append (Grid.verified22528.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q238xRead8 : Source := ((((Grid.page6144.discount.slice 0 1).append 1 (Grid.page11264.discount.slice 435 1)).append 2 ((Grid.page17408.discount.slice 301 1).append 1 (Grid.page23552.discount.slice 294 1))).append 4 (Grid.page29696.discount.slice 294 1))
private theorem q238xRead8Ok : q238xRead8.Valid 5 Sample.v :=
  ((((Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified11264.1.slice (i:=435) (m:=1) (by decide +kernel))).append ((Grid.verified17408.1.slice (i:=301) (m:=1) (by decide +kernel)).append (Grid.verified23552.1.slice (i:=294) (m:=1) (by decide +kernel)))).append (Grid.verified29696.1.slice (i:=294) (m:=1) (by decide +kernel)))
private def q238xRead9 : Source := ((Grid.aux0.phi.slice 0 1).append 1 (Grid.aux512.phi.pull 4 0x6d369a64d))
private theorem q238xRead9Ok : q238xRead9.Valid 5 Sample.phi :=
  ((Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.short 4 0x6d369a64d (by decide +kernel)))
private def q238xRead10 : Source := ((Grid.aux0.dphi.slice 0 1).append 1 (Grid.aux512.dphi.pull 4 0x6d369a64d))
private theorem q238xRead10Ok : q238xRead10.Valid 5 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 4 0x6d369a64d (by decide +kernel)))
private def q238xRead11 : Source := ((Grid.aux0.dphi.slice 1 1).append 1 (Grid.aux512.dphi.pull 4 0x6db6da84e))
private theorem q238xRead11Ok : q238xRead11.Valid 5 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 4 0x6db6da84e (by decide +kernel)))
private def q238xRead12 : Source := (Grid.aux1792.phi.pull 5 0xae572b95cae)
private theorem q238xRead12Ok : q238xRead12.Valid 5 Sample.phi :=
  (Grid.certified1792.phi.short 5 0xae572b95cae (by decide +kernel))
private def q238xRead13 : Source := (Grid.aux1792.dphi.pull 5 0xae572b95cae)
private theorem q238xRead13Ok : q238xRead13.Valid 5 Sample.dphi :=
  (Grid.certified1792.dphi.short 5 0xae572b95cae (by decide +kernel))
private def q238xRead14 : Source := (Grid.aux1792.dphi.pull 5 0xaf57abd5eaf)
private theorem q238xRead14Ok : q238xRead14.Valid 5 Sample.dphi :=
  (Grid.certified1792.dphi.short 5 0xaf57abd5eaf (by decide +kernel))
private def q238xRead15 : Source := ((Grid.aux0.sinc.slice 0 1).append 1 (Grid.aux512.sinc.pull 4 0x6d369a64d))
private theorem q238xRead15Ok : q238xRead15.Valid 5 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.short 4 0x6d369a64d (by decide +kernel)))
private def q238xRead16 : Source := (Grid.aux1792.sinc.pull 5 0xaf57abd5eaf)
private theorem q238xRead16Ok : q238xRead16.Valid 5 Sample.sinc :=
  (Grid.certified1792.sinc.short 5 0xaf57abd5eaf (by decide +kernel))
private def q238xRead17 : Source := ((Grid.aux0.th.slice 0 1).append 1 (Grid.aux512.th.pull 4 0x6d369a64d))
private theorem q238xRead17Ok : q238xRead17.Valid 5 Sample.th :=
  ((Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.th.short 4 0x6d369a64d (by decide +kernel)))
private def q238xRead18 : Source := (Grid.aux1792.th.pull 5 0xaf57abd5eaf)
private theorem q238xRead18Ok : q238xRead18.Valid 5 Sample.th :=
  (Grid.certified1792.th.short 5 0xaf57abd5eaf (by decide +kernel))
def q238xInput : Cubes := ⟨⟨⟨0x040006000000000000000000000000000400048000000000000000000000000004000300000000000000000000000000040001800000000000000000000000000400000000000000,true⟩,⟨0x040007800000000000000000000000000400060000000000000000000000000004000480000000000000000000000000040003000000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400005f0d55555400000000000000000400005e23ffffff00000000000000000400005e23ffffff0000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000056c362f6ac00000000000000000400004ecaecf88800000000000000000400004ecaecf8880000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040000ea73edf8c60000000000000000040000ea0b5e54200000000000000000040000ea0b5e54200000000000000000040000f341279d290000000000000000040000f341279d29,true⟩⟩⟩
def q238xContract : ContractData := ⟨⟨q238xRead1,q238xRead2⟩,⟨⟨0x0400002da000000000000000000000000400002da000000000000000000000000400002d30000000000000000000000004000024d000000000000000000000000400000000000000,true⟩,⟨q238xRead3,q238xRead4⟩⟩,⟨⟨0x0400005df000000000000000000000000400005de000000000000000000000000400005d400000000000000000000000040000515000000000000000000000000400000000000000,true⟩,⟨q238xRead5,q238xRead6⟩⟩,⟨0x040002155555555300000000000000000400021555555553000000000000000004000215555555530000000000000000040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f0000000000000000040003555555555f⟩,⟨q238xRead7,q238xRead8⟩,⟨⟨q238xRead9,⟨q238xRead10,q238xRead11⟩⟩,⟨q238xRead12,⟨q238xRead13,q238xRead14⟩⟩⟩,⟨q238xRead15,q238xRead16⟩,⟨q238xRead17,q238xRead18⟩,⟨⟨0x040001000007547b00000000000000000400010000933a830000000000000000040001000b83911b000000000000000004000100d94be66a00000000000000000400010000000000,0x04000100010d39ae000000000000000004000100152130e1000000000000000004000101ab072fca0000000000000000040001264338d39b00000000000000000400010000000000⟩,⟨0x0400012138f7ddc200000000000000000400011d3d6d6de900000000000000000400010c5c41e05e0000000000000000040000cea228d64300000000000000000400010aaaaaaaa8,0x040001d04d89cfa50000000000000000040001cf3487d3400000000000000000040001c9db18bb0e0000000000000000040001a960a362420000000000000000040002b9a9deaf62⟩,⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,0x040002b179815c5e0000000000000000040002b179815c5e0000000000000000040002b826691e9500000000000000000400035686f20a2e00000000000000000400010000000000⟩,⟨0x040000d62fca9bba0000000000000000040000d63830a0d70000000000000000040000d6e1b339f80000000000000000040000e5a259719500000000000000000400000000000000,true⟩,⟨0x040000b4c7c5e60f0000000000000000040000b4c7c5e60f0000000000000000040000b4c8f013f80000000000000000040000b4dd16afe30000000000000000040000b504f333f9,true⟩⟩⟩
theorem q238xContractValid : q238xContract.Valid 5 := ⟨⟨q238xRead1Ok,q238xRead2Ok⟩,⟨q238xRead3Ok,q238xRead4Ok⟩,⟨q238xRead5Ok,q238xRead6Ok⟩,⟨q238xRead7Ok,q238xRead8Ok⟩,⟨⟨q238xRead9Ok,⟨q238xRead10Ok,q238xRead11Ok⟩⟩,⟨q238xRead12Ok,⟨q238xRead13Ok,q238xRead14Ok⟩⟩⟩,⟨q238xRead15Ok,q238xRead16Ok⟩,⟨q238xRead17Ok,q238xRead18Ok⟩⟩
def q238xLeft : Cubes := ⟨⟨⟨0x040006000000000000000000000000000400048000000000000000000000000004000300000000000000000000000000040001800000000000000000000000000400000000000000,true⟩,⟨0x040006c000000000000000000000000004000540000000000000000000000000040003c000000000000000000000000004000240000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400005f0d55555400000000000000000400005f0d55555400000000000000000400005e23ffffff00000000000000000400004cb155555400000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000056c4604d3d000000000000000004000055809a08ce00000000000000000400004ede695b8a00000000000000000400002368f1376700000000000000000400000000000000,true⟩,⟨0x040000ea57c53aa20000000000000000040000e9d991e2a00000000000000000040000e7d5c6dba70000000000000000040000e1b31fa2de0000000000000000040000c6e0f123f1,true⟩⟩⟩
def q238xRight : Cubes := ⟨⟨⟨0x040006c000000000000000000000000004000540000000000000000000000000040003c000000000000000000000000004000240000000000000000000000000040000c000000000,true⟩,⟨0x040007800000000000000000000000000400060000000000000000000000000004000480000000000000000000000000040003000000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400005f0d55555400000000000000000400005f0d55555400000000000000000400005e23ffffff00000000000000000400004cb155555400000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000056c4604d3d000000000000000004000055809a08ce00000000000000000400004ede695b8a00000000000000000400002368f1376700000000000000000400000000000000,true⟩,⟨0x040000ea57c53aa20000000000000000040000e9d991e2a00000000000000000040000e7d5c6dba70000000000000000040000e1b31fa2de0000000000000000040000c6e0f123f1,true⟩⟩⟩
theorem q238xCheck : q238xContract.branchTo 5 .small q238xInput .r ⟨0x040000a0f2aaaaac0000000000000000040000a0f2aaaaac0000000000000000040000a1dc0000010000000000000000040000b34eaaaaac00000000000000000400010000000000,true⟩ ⟨0x0400004e5604189600000000000000000400004e5604189600000000000000000400004e5604189600000000000000000400004e5604189600000000000000000400004e56041896,true⟩ q238xLeft q238xRight = true := by decide +kernel
theorem q238xDone (hl : Solved p12 .small 85 5 q238xLeft) (hr : Solved p12 .small 85 5 q238xRight) : Solved p12 .small 86 5 q238xInput := q238xContractValid.branchTo q238xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
