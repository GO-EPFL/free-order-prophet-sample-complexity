import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q582xRead1 : Source := ((Grid.page13824.discount.slice 0 1).append 1 (Grid.page14336.discount.slice 256 1))
private theorem q582xRead1Ok : q582xRead1.Valid 2 Sample.v :=
  ((Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q582xRead2 : Source := ((Grid.page14336.discount.slice 256 1).append 1 (Grid.page15360.discount.slice 0 1))
private theorem q582xRead2Ok : q582xRead2.Valid 2 Sample.v :=
  ((Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q582xRead3 : Source := (Grid.page0.discount.slice 143 2)
private theorem q582xRead3Ok : q582xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.slice (i:=143) (m:=2) (by decide +kernel))
private def q582xRead4 : Source := (Grid.page0.discount.slice 144 2)
private theorem q582xRead4Ok : q582xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.slice (i:=144) (m:=2) (by decide +kernel))
private def q582xRead5 : Source := (Grid.page4608.discount.pull 2 0x34b9c)
private theorem q582xRead5Ok : q582xRead5.Valid 2 Sample.v :=
  (Grid.verified4608.1.pullFull 2 0x34b9c)
private def q582xRead6 : Source := (Grid.page4608.discount.pull 2 0x34d9d)
private theorem q582xRead6Ok : q582xRead6.Valid 2 Sample.v :=
  (Grid.verified4608.1.pullFull 2 0x34d9d)
private def q582xRead7 : Source := ((Grid.page12800.discount.slice 165 1).append 1 (Grid.page13312.discount.slice 421 1))
private theorem q582xRead7Ok : q582xRead7.Valid 2 Sample.v :=
  ((Grid.verified12800.1.slice (i:=165) (m:=1) (by decide +kernel)).append (Grid.verified13312.1.slice (i:=421) (m:=1) (by decide +kernel)))
private def q582xRead8 : Source := ((Grid.page13824.discount.slice 278 1).append 1 (Grid.page14848.discount.slice 22 1))
private theorem q582xRead8Ok : q582xRead8.Valid 2 Sample.v :=
  ((Grid.verified13824.1.slice (i:=278) (m:=1) (by decide +kernel)).append (Grid.verified14848.1.slice (i:=22) (m:=1) (by decide +kernel)))
private def q582xRead9 : Source := (Grid.aux256.phi.pull 2 0x1d2e9)
private theorem q582xRead9Ok : q582xRead9.Valid 2 Sample.phi :=
  (Grid.certified256.phi.short 2 0x1d2e9 (by decide +kernel))
private def q582xRead10 : Source := (Grid.aux256.dphi.pull 2 0x1d2e9)
private theorem q582xRead10Ok : q582xRead10.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x1d2e9 (by decide +kernel))
private def q582xRead11 : Source := (Grid.aux256.dphi.pull 2 0x1d4ea)
private theorem q582xRead11Ok : q582xRead11.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x1d4ea (by decide +kernel))
private def q582xRead12 : Source := (Grid.aux768.phi.pull 2 0xb45a)
private theorem q582xRead12Ok : q582xRead12.Valid 2 Sample.phi :=
  (Grid.certified768.phi.short 2 0xb45a (by decide +kernel))
private def q582xRead13 : Source := (Grid.aux768.dphi.pull 2 0xb45a)
private theorem q582xRead13Ok : q582xRead13.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0xb45a (by decide +kernel))
private def q582xRead14 : Source := (Grid.aux768.dphi.pull 2 0xb65b)
private theorem q582xRead14Ok : q582xRead14.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0xb65b (by decide +kernel))
private def q582xRead15 : Source := (Grid.aux256.sinc.pull 2 0x1d2e9)
private theorem q582xRead15Ok : q582xRead15.Valid 2 Sample.sinc :=
  (Grid.certified256.sinc.short 2 0x1d2e9 (by decide +kernel))
private def q582xRead16 : Source := (Grid.aux768.sinc.pull 2 0xb65b)
private theorem q582xRead16Ok : q582xRead16.Valid 2 Sample.sinc :=
  (Grid.certified768.sinc.short 2 0xb65b (by decide +kernel))
private def q582xRead17 : Source := (Grid.aux256.th.pull 2 0x1d2e9)
private theorem q582xRead17Ok : q582xRead17.Valid 2 Sample.th :=
  (Grid.certified256.th.short 2 0x1d2e9 (by decide +kernel))
private def q582xRead18 : Source := (Grid.aux768.th.pull 2 0xb65b)
private theorem q582xRead18Ok : q582xRead18.Valid 2 Sample.th :=
  (Grid.certified768.th.short 2 0xb65b (by decide +kernel))
private def q582xRead19 : Source := ((Grid.page13824.discount.slice 384 1).append 1 (Grid.page14848.discount.slice 128 1))
private theorem q582xRead19Ok : q582xRead19.Valid 2 Sample.v :=
  ((Grid.verified13824.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified14848.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q582xRead20 : Source := ((Grid.page13824.price.slice 0 1).append 1 (Grid.page14336.price.slice 256 1))
private theorem q582xRead20Ok : q582xRead20.Valid 2 Sample.U :=
  ((Grid.verified13824.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified14336.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q582xRead21 : Source := ((Grid.page14336.price.slice 257 1).append 1 (Grid.page15360.price.slice 1 1))
private theorem q582xRead21Ok : q582xRead21.Valid 2 Sample.U :=
  ((Grid.verified14336.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified15360.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q582xRead22 : Source := ((Grid.page13824.price.slice 384 1).append 1 (Grid.page14848.price.slice 128 1))
private theorem q582xRead22Ok : q582xRead22.Valid 2 Sample.U :=
  ((Grid.verified13824.2.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified14848.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q582xRead23 : Source := ((Grid.page13824.price.slice 385 1).append 1 (Grid.page14848.price.slice 129 1))
private theorem q582xRead23Ok : q582xRead23.Valid 2 Sample.U :=
  ((Grid.verified13824.2.slice (i:=385) (m:=1) (by decide +kernel)).append (Grid.verified14848.2.slice (i:=129) (m:=1) (by decide +kernel)))
private def q582xRead24 : Source := (Grid.page512.discount.pull 2 0x19ab2)
private theorem q582xRead24Ok : q582xRead24.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x19ab2)
private def q582xRead25 : Source := (Grid.page0.discount.slice 274 2)
private theorem q582xRead25Ok : q582xRead25.Valid 2 Sample.v :=
  (Grid.verified0.1.slice (i:=274) (m:=2) (by decide +kernel))
private def q582xRead26 : Source := (Grid.page0.discount.pull 2 0x3d3e9)
private theorem q582xRead26Ok : q582xRead26.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x3d3e9)
private def q582xRead27 : Source := (Grid.page512.discount.pull 2 0x2b55a)
private theorem q582xRead27Ok : q582xRead27.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x2b55a)
private def q582xRead28 : Source := (Grid.page1024.discount.pull 2 0x3c08)
private theorem q582xRead28Ok : q582xRead28.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x3c08)
private def q582xRead29 : Source := (Grid.page1536.discount.pull 2 0xcc4c)
private theorem q582xRead29Ok : q582xRead29.Valid 2 Sample.v :=
  (Grid.verified1536.1.pullFull 2 0xcc4c)
def q582xInput : Cubes := ⟨⟨⟨0x040003900000000000000000000000000400036000000000,true⟩,⟨0x040003c00000000000000000000000000400039000000000,true⟩⟩,⟨⟨0x04000011a9fbe76c000000000000000004000011a9fbe76c,true⟩,⟨0x04000015c28f5c29000000000000000004000015c28f5c29,true⟩⟩,⟨⟨0x040001bb7c0000000000000000000000040001bb7c000000,true⟩,⟨0x04000276f8000000000000000000000004000276f8000000,true⟩⟩,⟨⟨0x040000f0000000000000000000000000040000f000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q582xLeaf : LeafData := ⟨⟨⟨q582xRead1,q582xRead2⟩,⟨⟨0x0400000900000000000000000000000004000008f0000000,true⟩,⟨q582xRead3,q582xRead4⟩⟩,⟨⟨0x0400013a50000000000000000000000004000139c0000000,true⟩,⟨q582xRead5,q582xRead6⟩⟩,⟨0x04000bc3c3c3c3be000000000000000004000bc3c3c3c3be,0x04000e7e2519f907000000000000000004000e7e2519f907⟩,⟨q582xRead7,q582xRead8⟩,⟨⟨q582xRead9,⟨q582xRead10,q582xRead11⟩⟩,⟨q582xRead12,⟨q582xRead13,q582xRead14⟩⟩⟩,⟨q582xRead15,q582xRead16⟩,⟨q582xRead17,q582xRead18⟩,⟨⟨0x040001002e1176d7000000000000000004000100430ce110,0x040001005048f16100000000000000000400010074e1086c⟩,⟨0x040005c88bdf20010000000000000000040005be18d9e809,0x0400072eeba6127e000000000000000004000724ee19481f⟩,⟨0x04000067dd9d6225000000000000000004000067dd9d6225,0x04000093c674a873000000000000000004000093c674a873⟩,⟨0x040000f72951fd9f0000000000000000040000f73af62714,true⟩,⟨0x0400011c0580e97200000000000000000400011c0580e972,true⟩⟩⟩,⟨⟨q582xRead19,none⟩,⟨⟨q582xRead20,q582xRead21⟩,⟨q582xRead22,q582xRead23⟩,q582xRead24,q582xRead25,⟨0x040001062a60fdd8000000000000000004000107796455b2,0x0400010779645ebb00000000000000000400010911f8e44b⟩,⟨0x0400021f9eb1f1880000000000000000040002092dfeb911,0x0400021f9ec113060000000000000000040002092e0ca15e⟩,⟨0x04000234dfc03fdb00000000000000000400021f9eb2a0fd,0x04000234dfd0962700000000000000000400021f9ec1c27b⟩⟩,⟨⟨0x04000067dd9d6225000000000000000004000067dd9d6225,0x04000093c674a873000000000000000004000093c674a873,0x04000079fd4fe729000000000000000004000079fd4fe729,0x04000079fd4fe72a000000000000000004000079fd4fe72a⟩,⟨0x040000d3a85045070000000000000000040000d3a8504507,0x040000e4aab318ae0000000000000000040000e4aab318ae,0x040000dc6354d10d0000000000000000040000dc6354d10d,0x040000dc6354d10e0000000000000000040000dc6354d10e⟩,⟨0x040000dac3c573640000000000000000040000d464caaf8a,0x040000e057f9f6430000000000000000040000dac3c598c1,0x040000dda658b3d20000000000000000040000d7ae72aca6,0x040000dda658b3d30000000000000000040000d7ae72aca7⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000ef453f762f0000000000000000040000ec16b61c8b,0x040000f5fa8136c10000000000000000040000f402347882,0x040000f2d65bae7a0000000000000000040000f04a1547e4,0x040000f2d65bae7b0000000000000000040000f04a1547e5⟩⟩,⟨0x0400021f9eb1f1880000000000000000040002092dfeb911,0x04000234dfd0962700000000000000000400021f9ec1c27b,0x0400022a67b7f83f00000000000000000400021489a54ab3,0x0400022a67b7f84000000000000000000400021489a54ab4⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x04000bc3c3c3c3be000000000000000004000bc3c3c3c3be,0x04000e7e2519f907000000000000000004000e7e2519f907,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,none⟩
theorem q582xLeafValid : q582xLeaf.Valid 2 := ⟨⟨⟨q582xRead1Ok,q582xRead2Ok⟩,⟨q582xRead3Ok,q582xRead4Ok⟩,⟨q582xRead5Ok,q582xRead6Ok⟩,⟨q582xRead7Ok,q582xRead8Ok⟩,⟨⟨q582xRead9Ok,⟨q582xRead10Ok,q582xRead11Ok⟩⟩,⟨q582xRead12Ok,⟨q582xRead13Ok,q582xRead14Ok⟩⟩⟩,⟨q582xRead15Ok,q582xRead16Ok⟩,⟨q582xRead17Ok,q582xRead18Ok⟩⟩,⟨⟨q582xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q582xRead20Ok,q582xRead21Ok⟩,⟨q582xRead22Ok,q582xRead23Ok⟩,q582xRead24Ok,q582xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q582xPay : BasicRead := ⟨⟨q582xRead26,q582xRead27⟩,⟨q582xRead28,q582xRead29⟩,(.right ⟨0x0400076bdad880fb000000000000000004000667c33186b1,0x04000951d72a0d3a00000000000000000400080eb32068ac⟩ ⟨⟨0x0400021f9eb1f1880000000000000000040002092dfeb911,0x04000234dfd0962700000000000000000400021f9ec1c27b⟩,⟨0x0400001d0fe77cf200000000000000000400001e2574b301,0x0400003b1378932400000000000000000400003d796f9a21⟩⟩),⟨0x0400054a6a50b6e900000000000000000400054a6a50b6e9,0x0400054a6a50b6ea00000000000000000400054a6a50b6ea⟩,⟨0x040023404f846570000000000000000004001d396a91f6a0,0x040023404f846571000000000000000004001d396a91f6a1⟩⟩
theorem q582xPayValid : q582xPay.Valid 2 := ⟨⟨q582xRead26Ok,q582xRead27Ok⟩,⟨q582xRead28Ok,q582xRead29Ok⟩⟩
theorem q582xCheck : Mixed.Crossing.basic q582xLeaf 2 pMidSeven .long q582xInput q582xPay = true := by decide +kernel
theorem q582xDone  : Solved pMidSeven .long 1 2 q582xInput := Mixed.Crossing.basic_sound q582xLeafValid q582xPayValid q582xCheck
end FreeOrder.FullInfo.Packed.GenSevenLong
