import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q446xRead1 : Source := ((Grid.page12288.discount.slice 384 1).append 1 (Grid.page12800.discount.slice 256 1))
private theorem q446xRead1Ok : q446xRead1.Valid 2 Sample.v :=
  ((Grid.verified12288.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q446xRead2 : Source := ((Grid.page12800.discount.slice 256 1).append 1 (Grid.page13824.discount.slice 0 1))
private theorem q446xRead2Ok : q446xRead2.Valid 2 Sample.v :=
  ((Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q446xRead3 : Source := (Grid.page0.discount.pull 2 0x743a)
private theorem q446xRead3Ok : q446xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x743a)
private def q446xRead4 : Source := (Grid.page0.discount.pull 2 0x763b)
private theorem q446xRead4Ok : q446xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x763b)
private def q446xRead5 : Source := (Grid.page6144.discount.pull 2 0x214fa)
private theorem q446xRead5Ok : q446xRead5.Valid 2 Sample.v :=
  (Grid.verified6144.1.pullFull 2 0x214fa)
private def q446xRead6 : Source := (Grid.page6144.discount.pull 2 0x216fb)
private theorem q446xRead6Ok : q446xRead6.Valid 2 Sample.v :=
  (Grid.verified6144.1.pullFull 2 0x216fb)
private def q446xRead7 : Source := ((Grid.page11776.discount.slice 345 1).append 1 (Grid.page12288.discount.slice 343 1))
private theorem q446xRead7Ok : q446xRead7.Valid 2 Sample.v :=
  ((Grid.verified11776.1.slice (i:=345) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=343) (m:=1) (by decide +kernel)))
private def q446xRead8 : Source := ((Grid.page12288.discount.slice 465 1).append 1 (Grid.page13312.discount.slice 254 1))
private theorem q446xRead8Ok : q446xRead8.Valid 2 Sample.v :=
  ((Grid.verified12288.1.slice (i:=465) (m:=1) (by decide +kernel)).append (Grid.verified13312.1.slice (i:=254) (m:=1) (by decide +kernel)))
private def q446xRead9 : Source := (Grid.aux256.phi.pull 2 0x22e)
private theorem q446xRead9Ok : q446xRead9.Valid 2 Sample.phi :=
  (Grid.certified256.phi.short 2 0x22e (by decide +kernel))
private def q446xRead10 : Source := (Grid.aux256.dphi.pull 2 0x22e)
private theorem q446xRead10Ok : q446xRead10.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x22e (by decide +kernel))
private def q446xRead11 : Source := (Grid.aux256.dphi.pull 2 0x42f)
private theorem q446xRead11Ok : q446xRead11.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x42f (by decide +kernel))
private def q446xRead12 : Source := ((Grid.aux512.phi.slice 38 1).append 1 (Grid.aux256.phi.slice 168 1))
private theorem q446xRead12Ok : q446xRead12.Valid 2 Sample.phi :=
  ((Grid.certified512.phi.slice (i:=38) (m:=1) (by decide +kernel)).append (Grid.certified256.phi.slice (i:=168) (m:=1) (by decide +kernel)))
private def q446xRead13 : Source := ((Grid.aux512.dphi.slice 38 1).append 1 (Grid.aux256.dphi.slice 168 1))
private theorem q446xRead13Ok : q446xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=38) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=168) (m:=1) (by decide +kernel)))
private def q446xRead14 : Source := ((Grid.aux512.dphi.slice 39 1).append 1 (Grid.aux256.dphi.slice 169 1))
private theorem q446xRead14Ok : q446xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=39) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=169) (m:=1) (by decide +kernel)))
private def q446xRead15 : Source := (Grid.aux256.sinc.pull 2 0x22e)
private theorem q446xRead15Ok : q446xRead15.Valid 2 Sample.sinc :=
  (Grid.certified256.sinc.short 2 0x22e (by decide +kernel))
private def q446xRead16 : Source := ((Grid.aux512.sinc.slice 39 1).append 1 (Grid.aux256.sinc.slice 169 1))
private theorem q446xRead16Ok : q446xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified512.sinc.slice (i:=39) (m:=1) (by decide +kernel)).append (Grid.certified256.sinc.slice (i:=169) (m:=1) (by decide +kernel)))
private def q446xRead17 : Source := (Grid.aux256.th.pull 2 0x22e)
private theorem q446xRead17Ok : q446xRead17.Valid 2 Sample.th :=
  (Grid.certified256.th.short 2 0x22e (by decide +kernel))
private def q446xRead18 : Source := ((Grid.aux512.th.slice 39 1).append 1 (Grid.aux256.th.slice 169 1))
private theorem q446xRead18Ok : q446xRead18.Valid 2 Sample.th :=
  ((Grid.certified512.th.slice (i:=39) (m:=1) (by decide +kernel)).append (Grid.certified256.th.slice (i:=169) (m:=1) (by decide +kernel)))
private def q446xRead19 : Source := ((Grid.page12800.discount.slice 64 1).append 1 (Grid.page13312.discount.slice 128 1))
private theorem q446xRead19Ok : q446xRead19.Valid 2 Sample.v :=
  ((Grid.verified12800.1.slice (i:=64) (m:=1) (by decide +kernel)).append (Grid.verified13312.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q446xRead20 : Source := (Grid.aux256.phi.pull 2 0xa0a1)
private theorem q446xRead20Ok : q446xRead20.Valid 2 Sample.phi :=
  (Grid.certified256.phi.short 2 0xa0a1 (by decide +kernel))
private def q446xRead21 : Source := (Grid.aux256.dphi.pull 2 0xa0a1)
private theorem q446xRead21Ok : q446xRead21.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0xa0a1 (by decide +kernel))
private def q446xRead22 : Source := (Grid.aux256.dphi.pull 2 0xa2a2)
private theorem q446xRead22Ok : q446xRead22.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0xa2a2 (by decide +kernel))
private def q446xRead23 : Source := ((Grid.page12288.price.slice 384 1).append 1 (Grid.page12800.price.slice 256 1))
private theorem q446xRead23Ok : q446xRead23.Valid 2 Sample.U :=
  ((Grid.verified12288.2.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified12800.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q446xRead24 : Source := ((Grid.page12800.price.slice 257 1).append 1 (Grid.page13824.price.slice 1 1))
private theorem q446xRead24Ok : q446xRead24.Valid 2 Sample.U :=
  ((Grid.verified12800.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified13824.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q446xRead25 : Source := ((Grid.page12800.price.slice 64 1).append 1 (Grid.page13312.price.slice 128 1))
private theorem q446xRead25Ok : q446xRead25.Valid 2 Sample.U :=
  ((Grid.verified12800.2.slice (i:=64) (m:=1) (by decide +kernel)).append (Grid.verified13312.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q446xRead26 : Source := ((Grid.page12800.price.slice 65 1).append 1 (Grid.page13312.price.slice 129 1))
private theorem q446xRead26Ok : q446xRead26.Valid 2 Sample.U :=
  ((Grid.verified12800.2.slice (i:=65) (m:=1) (by decide +kernel)).append (Grid.verified13312.2.slice (i:=129) (m:=1) (by decide +kernel)))
private def q446xRead27 : Source := (Grid.page0.discount.pull 2 0x28f39)
private theorem q446xRead27Ok : q446xRead27.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x28f39)
private def q446xRead28 : Source := (Grid.page0.discount.pull 2 0xda6d)
private theorem q446xRead28Ok : q446xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xda6d)
private def q446xRead29 : Source := (Grid.aux256.psi.pull 2 0xa0a1)
private theorem q446xRead29Ok : q446xRead29.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0xa0a1 (by decide +kernel))
private def q446xRead30 : Source := (Grid.aux256.psi.pull 2 0xa2a2)
private theorem q446xRead30Ok : q446xRead30.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0xa2a2 (by decide +kernel))
private def q446xRead31 : Source := (Grid.aux256.psi.pull 2 0x22e)
private theorem q446xRead31Ok : q446xRead31.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0x22e (by decide +kernel))
private def q446xRead32 : Source := ((Grid.aux512.psi.slice 39 1).append 1 (Grid.aux256.psi.slice 169 1))
private theorem q446xRead32Ok : q446xRead32.Valid 2 Sample.psi :=
  ((Grid.certified512.psi.slice (i:=39) (m:=1) (by decide +kernel)).append (Grid.certified256.psi.slice (i:=169) (m:=1) (by decide +kernel)))
private def q446xRead33 : Source := (Grid.page0.discount.pull 2 0x2032e)
private theorem q446xRead33Ok : q446xRead33.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x2032e)
private def q446xRead34 : Source := ((Grid.page512.discount.slice 38 1).append 1 (Grid.page0.discount.slice 424 1))
private theorem q446xRead34Ok : q446xRead34.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=38) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=424) (m:=1) (by decide +kernel)))
private def q446xRead35 : Source := (Grid.page0.discount.pull 2 0x3a7fa)
private theorem q446xRead35Ok : q446xRead35.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x3a7fa)
private def q446xRead36 : Source := (Grid.page512.discount.pull 2 0x21f7e)
private theorem q446xRead36Ok : q446xRead36.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x21f7e)
def q446xInput : Cubes := ⟨⟨⟨0x040003300000000000000000000000000400031800000000,true⟩,⟨0x040003600000000000000000000000000400033000000000,true⟩⟩,⟨⟨0x04000007ae147ae1000000000000000004000007ae147ae1,true⟩,⟨0x0400000ac083126f00000000000000000400000ac083126f,true⟩⟩,⟨⟨0x040002193a000000000000000000000004000276f8000000,true⟩,⟨0x04000276f800000000000000000000000400033274000000,true⟩⟩,⟨⟨0x040000e0000000000000000000000000040000e000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q446xLeaf : LeafData := ⟨⟨⟨q446xRead1,q446xRead2⟩,⟨⟨0x04000003a0000000000000000000000004000003a0000000,true⟩,⟨q446xRead3,q446xRead4⟩⟩,⟨⟨0x04000190a000000000000000000000000400018fa0000000,true⟩,⟨q446xRead5,q446xRead6⟩⟩,⟨0x040017cf3cf3ce550000000000000000040017cf3cf3ce55,0x040021555555568d0000000000000000040021555555568d⟩,⟨q446xRead7,q446xRead8⟩,⟨⟨q446xRead9,⟨q446xRead10,q446xRead11⟩⟩,⟨q446xRead12,⟨q446xRead13,q446xRead14⟩⟩⟩,⟨q446xRead15,q446xRead16⟩,⟨q446xRead17,q446xRead18⟩,⟨⟨0x040001005725a0f400000000000000000400010081b2e803,0x04000100899e797b000000000000000004000100b0a349c4⟩,⟨0x04000b76e0eca521000000000000000004000b658347bb31,0x04001031d66077b200000000000000000400101178c8ff11⟩,⟨0x04000067dd9d622500000000000000000400005012b05ca9,0x04000079fd4fe72a000000000000000004000067dd9d6226⟩,⟨0x040000fc65355e2c0000000000000000040000fc786666e7,true⟩,⟨0x0400011c24bad3cc00000000000000000400014398a75ab1,true⟩⟩⟩,⟨⟨q446xRead19,(some ⟨⟨q446xRead20,⟨q446xRead21,q446xRead22⟩⟩,⟨q446xRead10,q446xRead14⟩,⟨⟨q446xRead9,⟨q446xRead10,q446xRead11⟩⟩,⟨q446xRead12,⟨q446xRead13,q446xRead14⟩⟩⟩⟩)⟩,⟨⟨q446xRead23,q446xRead24⟩,⟨q446xRead25,q446xRead26⟩,q446xRead27,q446xRead28,⟨0x0400010911f8d9d200000000000000000400010b0572e618,0x0400010b0572f23c00000000000000000400010c27ec5612⟩,⟨0x040001f1bcaa551d0000000000000000040001e5b5473d81,0x040001f1bcb704550000000000000000040001e5b55351ab⟩,⟨0x040002092dff6a2c0000000000000000040001f1bcab05b9,0x040002092e0d52790000000000000000040001f1bcb7b4f1⟩⟩,⟨⟨0x04000067dd9d622500000000000000000400005012b05ca9,0x04000079fd4fe72a000000000000000004000067dd9d6226,0x04000070334e761000000000000000000400005a6e37bda8,0x04000070334e761100000000000000000400005a6e37bda9⟩,⟨0x040000e7fc3b0ea50000000000000000040000e1b1c0089d,0x040000f0d6777bb80000000000000000040000ee5fccaf34,0x040000ec918d0a910000000000000000040000e852c73348,0x040000ec918d0a920000000000000000040000e852c73349⟩,⟨0x040000cd2f91b4a20000000000000000040000c9426c5905,0x040000d464cad7e00000000000000000040000cd2f91dfa4,0x040000d0e57e47bd0000000000000000040000cb3feb870b,0x040000d0e57e47be0000000000000000040000cb3feb870c⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000e85c901e630000000000000000040000df983af827,0x040000eed945b1210000000000000000040000e85c90350c,0x040000ebc84f86880000000000000000040000e4126b457d,0x040000ebc84f86890000000000000000040000e4126b457e⟩⟩,⟨0x040001f1bcaa551d0000000000000000040001e5b5473d81,0x040002092e0d52790000000000000000040001f1bcb7b4f1,0x040001fd921571e80000000000000000040001ebbec260f5,0x040001fd921571e90000000000000000040001ebbec260f6⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x040017cf3cf3ce550000000000000000040017cf3cf3ce55,0x040021555555568d0000000000000000040021555555568d,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,(some ⟨⟨⟨q446xRead29,q446xRead30⟩,⟨q446xRead10,q446xRead14⟩,⟨⟨q446xRead9,⟨q446xRead10,q446xRead11⟩⟩,⟨q446xRead12,⟨q446xRead13,q446xRead14⟩⟩⟩,⟨q446xRead31,q446xRead32⟩,⟨0x040000f2fa6ccb730000000000000000040000ef326fabdb,0x040000f806b20d620000000000000000040000f6a6effa66⟩⟩,⟨0x040001e9dd46d4110000000000000000040001dc857ea6f4,0x04000207c6b3c6450000000000000000040001ee0b50196b,0x040001f8608f29630000000000000000040001e51fe8f707,0x040001f8608f29640000000000000000040001e51fe8f708⟩⟩)⟩
theorem q446xLeafValid : q446xLeaf.Valid 2 := ⟨⟨⟨q446xRead1Ok,q446xRead2Ok⟩,⟨q446xRead3Ok,q446xRead4Ok⟩,⟨q446xRead5Ok,q446xRead6Ok⟩,⟨q446xRead7Ok,q446xRead8Ok⟩,⟨⟨q446xRead9Ok,⟨q446xRead10Ok,q446xRead11Ok⟩⟩,⟨q446xRead12Ok,⟨q446xRead13Ok,q446xRead14Ok⟩⟩⟩,⟨q446xRead15Ok,q446xRead16Ok⟩,⟨q446xRead17Ok,q446xRead18Ok⟩⟩,⟨⟨q446xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q446xRead20Ok,⟨q446xRead21Ok,q446xRead22Ok⟩⟩,⟨q446xRead10Ok,q446xRead14Ok⟩,⟨⟨q446xRead9Ok,⟨q446xRead10Ok,q446xRead11Ok⟩⟩,⟨q446xRead12Ok,⟨q446xRead13Ok,q446xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q446xRead23Ok,q446xRead24Ok⟩,⟨q446xRead25Ok,q446xRead26Ok⟩,q446xRead27Ok,q446xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q446xRead29Ok,q446xRead30Ok⟩,⟨q446xRead10Ok,q446xRead14Ok⟩,⟨⟨q446xRead9Ok,⟨q446xRead10Ok,q446xRead11Ok⟩⟩,⟨q446xRead12Ok,⟨q446xRead13Ok,q446xRead14Ok⟩⟩⟩,⟨q446xRead31Ok,q446xRead32Ok⟩⟩)⟩
def q446xPay : BasicRead := ⟨⟨q446xRead33,q446xRead34⟩,⟨q446xRead35,q446xRead36⟩,(.right ⟨0x04000589abdabbd20000000000000000040005449a04472e,0x040006fa9b63f3860000000000000000040005eb119429bf⟩ ⟨⟨0x040001f1bcaa551d0000000000000000040001e5b5473d81,0x040002092e0d52790000000000000000040001f1bcb7b4f1⟩,⟨0x0400001f75fb809e00000000000000000400001d20d8b418,0x04000037850053f800000000000000000400002da51704f9⟩⟩),⟨0x04000a2b334f15a70000000000000000040007f55d21d949,0x04000a2b334f15a80000000000000000040007f55d21d94a⟩,⟨0x0400183a4fdcf5fb00000000000000000400160f44f1ea30,0x0400183a4fdcf5fc00000000000000000400160f44f1ea31⟩⟩
theorem q446xPayValid : q446xPay.Valid 2 := ⟨⟨q446xRead33Ok,q446xRead34Ok⟩,⟨q446xRead35Ok,q446xRead36Ok⟩⟩
theorem q446xCheck : Mixed.Crossing.basic q446xLeaf 2 pMiddleFour .long q446xInput q446xPay = true := by decide +kernel
theorem q446xDone  : Solved pMiddleFour .long 1 2 q446xInput := Mixed.Crossing.basic_sound q446xLeafValid q446xPayValid q446xCheck
end FreeOrder.FullInfo.Packed.GenFourLong
