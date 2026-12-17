import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page12
import FreeOrder.FullInfo.AuxGrid.Page23
import FreeOrder.FullInfo.AuxGrid.Page35
import FreeOrder.FullInfo.AuxGrid.Page47
import FreeOrder.FullInfo.HighGrid.Tile60416
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page29
import FreeOrder.FullInfo.PriceGrid.Page30
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q340xRead1 : Source := ((((Grid.page0.discount.slice 0 1).append 1 (Grid.page12288.discount.slice 0 1)).append 2 ((Grid.page24576.discount.slice 0 1).append 1 (Grid.page36864.discount.slice 0 1))).append 4 (Grid.page49152.discount.slice 0 1))
private theorem q340xRead1Ok : q340xRead1.Valid 5 Sample.v :=
  ((((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified36864.1.slice (i:=0) (m:=1) (by decide +kernel)))).append (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q340xRead2 : Source := ((((Grid.page12288.discount.slice 0 1).append 1 (Grid.page24576.discount.slice 0 1)).append 2 ((Grid.page36864.discount.slice 0 1).append 1 (Grid.page49152.discount.slice 0 1))).append 4 (Grid.page61440.discount.slice 0 1))
private theorem q340xRead2Ok : q340xRead2.Valid 5 Sample.v :=
  ((((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified36864.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel)))).append (Grid.verified61440.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q340xRead3 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page1024.discount.pull 4 0x9dcee7731))
private theorem q340xRead3Ok : q340xRead3.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 4 0x9dcee7731))
private def q340xRead4 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page1024.discount.pull 4 0x9e4f27932))
private theorem q340xRead4Ok : q340xRead4.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 4 0x9e4f27932))
private def q340xRead5 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.pull 4 0x502814099))
private theorem q340xRead5Ok : q340xRead5.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 4 0x502814099))
private def q340xRead6 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page512.discount.pull 4 0x50a85429a))
private theorem q340xRead6Ok : q340xRead6.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 4 0x50a85429a))
private def q340xRead7 : Source := (Grid.page0.discount.pull 5 0x0)
private theorem q340xRead7Ok : q340xRead7.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x0)
private def q340xRead8 : Source := ((((Grid.page10240.discount.slice 81 1).append 1 (Grid.page22528.discount.slice 81 1)).append 2 ((Grid.page34816.discount.slice 81 1).append 1 (Grid.page47104.discount.slice 81 1))).append 4 (Grid.page59392.discount.slice 81 1))
private theorem q340xRead8Ok : q340xRead8.Valid 5 Sample.v :=
  ((((Grid.verified10240.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified22528.1.slice (i:=81) (m:=1) (by decide +kernel))).append ((Grid.verified34816.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified47104.1.slice (i:=81) (m:=1) (by decide +kernel)))).append (Grid.verified59392.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q340xRead9 : Source := (Grid.aux1792.phi.pull 5 0xae572b95cae)
private theorem q340xRead9Ok : q340xRead9.Valid 5 Sample.phi :=
  (Grid.certified1792.phi.short 5 0xae572b95cae (by decide +kernel))
private def q340xRead10 : Source := (Grid.aux1792.dphi.pull 5 0xae572b95cae)
private theorem q340xRead10Ok : q340xRead10.Valid 5 Sample.dphi :=
  (Grid.certified1792.dphi.short 5 0xae572b95cae (by decide +kernel))
private def q340xRead11 : Source := (Grid.aux1792.dphi.pull 5 0xaf57abd5eaf)
private theorem q340xRead11Ok : q340xRead11.Valid 5 Sample.dphi :=
  (Grid.certified1792.dphi.short 5 0xaf57abd5eaf (by decide +kernel))
private def q340xRead12 : Source := ((((Grid.aux12288.phi.slice 0 1).append 1 (Grid.aux23808.phi.slice 103 1)).append 2 ((Grid.aux36096.phi.slice 96 1).append 1 (Grid.aux48384.phi.slice 96 1))).append 4 (Grid.aux60672.phi.slice 96 1))
private theorem q340xRead12Ok : q340xRead12.Valid 5 Sample.phi :=
  ((((Grid.certified12288.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified23808.phi.slice (i:=103) (m:=1) (by decide +kernel))).append ((Grid.certified36096.phi.slice (i:=96) (m:=1) (by decide +kernel)).append (Grid.certified48384.phi.slice (i:=96) (m:=1) (by decide +kernel)))).append (Grid.certified60672.phi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q340xRead13 : Source := ((((Grid.aux12288.dphi.slice 0 1).append 1 (Grid.aux23808.dphi.slice 103 1)).append 2 ((Grid.aux36096.dphi.slice 96 1).append 1 (Grid.aux48384.dphi.slice 96 1))).append 4 (Grid.aux60672.dphi.slice 96 1))
private theorem q340xRead13Ok : q340xRead13.Valid 5 Sample.dphi :=
  ((((Grid.certified12288.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified23808.dphi.slice (i:=103) (m:=1) (by decide +kernel))).append ((Grid.certified36096.dphi.slice (i:=96) (m:=1) (by decide +kernel)).append (Grid.certified48384.dphi.slice (i:=96) (m:=1) (by decide +kernel)))).append (Grid.certified60672.dphi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q340xRead14 : Source := ((((Grid.aux12288.dphi.slice 1 1).append 1 (Grid.aux23808.dphi.slice 104 1)).append 2 ((Grid.aux36096.dphi.slice 97 1).append 1 (Grid.aux48384.dphi.slice 97 1))).append 4 (Grid.aux60672.dphi.slice 97 1))
private theorem q340xRead14Ok : q340xRead14.Valid 5 Sample.dphi :=
  ((((Grid.certified12288.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified23808.dphi.slice (i:=104) (m:=1) (by decide +kernel))).append ((Grid.certified36096.dphi.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified48384.dphi.slice (i:=97) (m:=1) (by decide +kernel)))).append (Grid.certified60672.dphi.slice (i:=97) (m:=1) (by decide +kernel)))
private def q340xRead15 : Source := (Grid.aux1792.sinc.pull 5 0xae572b95cae)
private theorem q340xRead15Ok : q340xRead15.Valid 5 Sample.sinc :=
  (Grid.certified1792.sinc.short 5 0xae572b95cae (by decide +kernel))
private def q340xRead16 : Source := ((((Grid.aux12288.sinc.slice 1 1).append 1 (Grid.aux23808.sinc.slice 104 1)).append 2 ((Grid.aux36096.sinc.slice 97 1).append 1 (Grid.aux48384.sinc.slice 97 1))).append 4 (Grid.aux60672.sinc.slice 97 1))
private theorem q340xRead16Ok : q340xRead16.Valid 5 Sample.sinc :=
  ((((Grid.certified12288.sinc.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified23808.sinc.slice (i:=104) (m:=1) (by decide +kernel))).append ((Grid.certified36096.sinc.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified48384.sinc.slice (i:=97) (m:=1) (by decide +kernel)))).append (Grid.certified60672.sinc.slice (i:=97) (m:=1) (by decide +kernel)))
private def q340xRead17 : Source := (Grid.aux1792.th.pull 5 0xae572b95cae)
private theorem q340xRead17Ok : q340xRead17.Valid 5 Sample.th :=
  (Grid.certified1792.th.short 5 0xae572b95cae (by decide +kernel))
private def q340xRead18 : Source := ((((Grid.aux12288.th.slice 1 1).append 1 (Grid.aux23808.th.slice 104 1)).append 2 ((Grid.aux36096.th.slice 97 1).append 1 (Grid.aux48384.th.slice 97 1))).append 4 (Grid.aux60672.th.slice 97 1))
private theorem q340xRead18Ok : q340xRead18.Valid 5 Sample.th :=
  ((((Grid.certified12288.th.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified23808.th.slice (i:=104) (m:=1) (by decide +kernel))).append ((Grid.certified36096.th.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified48384.th.slice (i:=97) (m:=1) (by decide +kernel)))).append (Grid.certified60672.th.slice (i:=97) (m:=1) (by decide +kernel)))
def q340xInput : Cubes := ⟨⟨⟨0x04000c000000000000000000000000000400090000000000000000000000000004000600000000000000000000000000040003000000000000000000000000000400000000000000,true⟩,⟨0x04000f0000000000000000000000000004000c0000000000000000000000000004000900000000000000000000000000040006000000000000000000000000000400030000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x04002528800000300000000000000000040018a8800000200000000000000000040018a880000020000000000000000004000c8000000010000000000000000004000c8000000010,true⟩⟩,⟨⟨0x040000000000128b000000000000000004000000001d3906000000000000000004000000001d39060000000000000000040000002e0d4db70000000000000000040000002e0d4db7,true⟩,⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q340xContract : ContractData := ⟨⟨q340xRead1,q340xRead2⟩,⟨⟨0x04000053b0000000000000000000000004000053b0000000000000000000000004000053b00000000000000000000000040000531000000000000000000000000400000000000000,true⟩,⟨q340xRead3,q340xRead4⟩⟩,⟨⟨0x0400002a0000000000000000000000000400002a0000000000000000000000000400002a000000000000000000000000040000299000000000000000000000000400000000000000,true⟩,⟨q340xRead5,q340xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558000000000000000004000215555555580000000000000000040002155555555800000000000000000400021555555558⟩,⟨q340xRead7,q340xRead8⟩,⟨⟨q340xRead9,⟨q340xRead10,q340xRead11⟩⟩,⟨q340xRead12,⟨q340xRead13,q340xRead14⟩⟩⟩,⟨q340xRead15,q340xRead16⟩,⟨q340xRead17,q340xRead18⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c50000000000000000040000b1c71c71c50000000000000000040000b1c71c71c50000000000000000040000b1c71c71c5,0x0400021555440de800000000000000000400021553fa468d0000000000000000040002153a1bcf8e000000000000000004000213349572450000000000000000040001ed9dfa17c0⟩,⟨0x040000084857df8400000000000000000400000a61c6dbd800000000000000000400000de826e54c0000000000000000040000150cb13328000000000000000004000028f5c28f5b,0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040003e4e457889d00000000000000000400037a69f4e8740000000000000000040003015667c84600000000000000000400027154905aae0000000000000000040001c0482beb37,true⟩⟩⟩
theorem q340xContractValid : q340xContract.Valid 5 := ⟨⟨q340xRead1Ok,q340xRead2Ok⟩,⟨q340xRead3Ok,q340xRead4Ok⟩,⟨q340xRead5Ok,q340xRead6Ok⟩,⟨q340xRead7Ok,q340xRead8Ok⟩,⟨⟨q340xRead9Ok,⟨q340xRead10Ok,q340xRead11Ok⟩⟩,⟨q340xRead12Ok,⟨q340xRead13Ok,q340xRead14Ok⟩⟩⟩,⟨q340xRead15Ok,q340xRead16Ok⟩,⟨q340xRead17Ok,q340xRead18Ok⟩⟩
def q340xLeft : Cubes := ⟨⟨⟨0x04000c000000000000000000000000000400090000000000000000000000000004000600000000000000000000000000040003000000000000000000000000000400000000000000,true⟩,⟨0x04000d8000000000000000000000000004000a8000000000000000000000000004000780000000000000000000000000040004800000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x04001ee8800000280000000000000000040018a88000002000000000000000000400126880000018000000000000000004000c296955556500000000000000000400064000000008,true⟩⟩,⟨⟨0x0400000000017475000000000000000004000000001d3906000000000000000004000000024af4710000000000000000040000002e0d4db70000000000000000040000039cfa7ef0,true⟩,⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q340xRight : Cubes := ⟨⟨⟨0x04000d8000000000000000000000000004000a8000000000000000000000000004000780000000000000000000000000040004800000000000000000000000000400018000000000,true⟩,⟨0x04000f0000000000000000000000000004000c0000000000000000000000000004000900000000000000000000000000040006000000000000000000000000000400030000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x04001ee8800000280000000000000000040018a88000002000000000000000000400126880000018000000000000000004000c296955556500000000000000000400064000000008,true⟩⟩,⟨⟨0x0400000000017475000000000000000004000000001d3906000000000000000004000000024af4710000000000000000040000002e0d4db70000000000000000040000039cfa7ef0,true⟩,⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩⟩
theorem q340xCheck : Quick.ContractData.branchTo q340xContract 5 .long q340xInput .r ⟨0x040000f7b7a8207b0000000000000000040000f59e3924270000000000000000040000f217d91ab30000000000000000040000eaf34eccd70000000000000000040000d70a3d70a4,true⟩ ⟨0x040000800000000200000000000000000400008000000002000000000000000004000080000000020000000000000000040000800000000200000000000000000400008000000002,true⟩ q340xLeft q340xRight = true := by decide +kernel
theorem q340xDone (hl : Solved p13 .long 86 5 q340xLeft) (hr : Solved p13 .long 86 5 q340xRight) : Solved p13 .long 87 5 q340xInput := Quick.branchTo q340xContractValid q340xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13
