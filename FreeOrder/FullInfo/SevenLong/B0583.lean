import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q583xRead1 : Source := ((Grid.page11264.discount.slice 256 1).append 1 (Grid.page11776.discount.slice 128 1))
private theorem q583xRead1Ok : q583xRead1.Valid 2 Sample.v :=
  ((Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q583xRead2 : Source := ((Grid.page11776.discount.slice 128 1).append 1 (Grid.page12288.discount.slice 0 1))
private theorem q583xRead2Ok : q583xRead2.Valid 2 Sample.v :=
  ((Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q583xRead3 : Source := (Grid.page0.discount.slice 138 2)
private theorem q583xRead3Ok : q583xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.slice (i:=138) (m:=2) (by decide +kernel))
private def q583xRead4 : Source := (Grid.page0.discount.slice 139 2)
private theorem q583xRead4Ok : q583xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.slice (i:=139) (m:=2) (by decide +kernel))
private def q583xRead5 : Source := (Grid.page4608.discount.pull 2 0x2e363)
private theorem q583xRead5Ok : q583xRead5.Valid 2 Sample.v :=
  (Grid.verified4608.1.pullFull 2 0x2e363)
private def q583xRead6 : Source := (Grid.page4608.discount.pull 2 0x2e564)
private theorem q583xRead6Ok : q583xRead6.Valid 2 Sample.v :=
  (Grid.verified4608.1.pullFull 2 0x2e564)
private def q583xRead7 : Source := ((Grid.page10240.discount.slice 421 1).append 1 (Grid.page10752.discount.slice 293 1))
private theorem q583xRead7Ok : q583xRead7.Valid 2 Sample.v :=
  ((Grid.verified10240.1.slice (i:=421) (m:=1) (by decide +kernel)).append (Grid.verified10752.1.slice (i:=293) (m:=1) (by decide +kernel)))
private def q583xRead8 : Source := ((Grid.page11264.discount.slice 150 1).append 1 (Grid.page11776.discount.slice 22 1))
private theorem q583xRead8Ok : q583xRead8.Valid 2 Sample.v :=
  ((Grid.verified11264.1.slice (i:=150) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=22) (m:=1) (by decide +kernel)))
private def q583xRead9 : Source := (Grid.aux256.phi.pull 2 0x1d2e9)
private theorem q583xRead9Ok : q583xRead9.Valid 2 Sample.phi :=
  (Grid.certified256.phi.short 2 0x1d2e9 (by decide +kernel))
private def q583xRead10 : Source := (Grid.aux256.dphi.pull 2 0x1d2e9)
private theorem q583xRead10Ok : q583xRead10.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x1d2e9 (by decide +kernel))
private def q583xRead11 : Source := (Grid.aux256.dphi.pull 2 0x1d4ea)
private theorem q583xRead11Ok : q583xRead11.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x1d4ea (by decide +kernel))
private def q583xRead12 : Source := (Grid.aux768.phi.pull 2 0xb45a)
private theorem q583xRead12Ok : q583xRead12.Valid 2 Sample.phi :=
  (Grid.certified768.phi.short 2 0xb45a (by decide +kernel))
private def q583xRead13 : Source := (Grid.aux768.dphi.pull 2 0xb45a)
private theorem q583xRead13Ok : q583xRead13.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0xb45a (by decide +kernel))
private def q583xRead14 : Source := (Grid.aux768.dphi.pull 2 0xb65b)
private theorem q583xRead14Ok : q583xRead14.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0xb65b (by decide +kernel))
private def q583xRead15 : Source := (Grid.aux256.sinc.pull 2 0x1d2e9)
private theorem q583xRead15Ok : q583xRead15.Valid 2 Sample.sinc :=
  (Grid.certified256.sinc.short 2 0x1d2e9 (by decide +kernel))
private def q583xRead16 : Source := (Grid.aux768.sinc.pull 2 0xb65b)
private theorem q583xRead16Ok : q583xRead16.Valid 2 Sample.sinc :=
  (Grid.certified768.sinc.short 2 0xb65b (by decide +kernel))
private def q583xRead17 : Source := (Grid.aux256.th.pull 2 0x1d2e9)
private theorem q583xRead17Ok : q583xRead17.Valid 2 Sample.th :=
  (Grid.certified256.th.short 2 0x1d2e9 (by decide +kernel))
private def q583xRead18 : Source := (Grid.aux768.th.pull 2 0xb65b)
private theorem q583xRead18Ok : q583xRead18.Valid 2 Sample.th :=
  (Grid.certified768.th.short 2 0xb65b (by decide +kernel))
private def q583xRead19 : Source := ((Grid.page11264.discount.slice 448 1).append 1 (Grid.page11776.discount.slice 320 1))
private theorem q583xRead19Ok : q583xRead19.Valid 2 Sample.v :=
  ((Grid.verified11264.1.slice (i:=448) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=320) (m:=1) (by decide +kernel)))
private def q583xRead20 : Source := (Grid.aux512.phi.pull 2 0x12a95)
private theorem q583xRead20Ok : q583xRead20.Valid 2 Sample.phi :=
  (Grid.certified512.phi.short 2 0x12a95 (by decide +kernel))
private def q583xRead21 : Source := (Grid.aux512.dphi.pull 2 0x12a95)
private theorem q583xRead21Ok : q583xRead21.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x12a95 (by decide +kernel))
private def q583xRead22 : Source := (Grid.aux512.dphi.pull 2 0x12c96)
private theorem q583xRead22Ok : q583xRead22.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x12c96 (by decide +kernel))
private def q583xRead23 : Source := ((Grid.page11264.price.slice 256 1).append 1 (Grid.page11776.price.slice 128 1))
private theorem q583xRead23Ok : q583xRead23.Valid 2 Sample.U :=
  ((Grid.verified11264.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified11776.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q583xRead24 : Source := ((Grid.page11776.price.slice 129 1).append 1 (Grid.page12288.price.slice 1 1))
private theorem q583xRead24Ok : q583xRead24.Valid 2 Sample.U :=
  ((Grid.verified11776.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified12288.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q583xRead25 : Source := ((Grid.page11264.price.slice 448 1).append 1 (Grid.page11776.price.slice 320 1))
private theorem q583xRead25Ok : q583xRead25.Valid 2 Sample.U :=
  ((Grid.verified11264.2.slice (i:=448) (m:=1) (by decide +kernel)).append (Grid.verified11776.2.slice (i:=320) (m:=1) (by decide +kernel)))
private def q583xRead26 : Source := ((Grid.page11264.price.slice 449 1).append 1 (Grid.page11776.price.slice 321 1))
private theorem q583xRead26Ok : q583xRead26.Valid 2 Sample.U :=
  ((Grid.verified11264.2.slice (i:=449) (m:=1) (by decide +kernel)).append (Grid.verified11776.2.slice (i:=321) (m:=1) (by decide +kernel)))
private def q583xRead27 : Source := (Grid.page512.discount.pull 2 0xb84d)
private theorem q583xRead27Ok : q583xRead27.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0xb84d)
private def q583xRead28 : Source := (Grid.page0.discount.slice 248 2)
private theorem q583xRead28Ok : q583xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.slice (i:=248) (m:=2) (by decide +kernel))
private def q583xRead29 : Source := (Grid.aux512.psi.pull 2 0x12a95)
private theorem q583xRead29Ok : q583xRead29.Valid 2 Sample.psi :=
  (Grid.certified512.psi.short 2 0x12a95 (by decide +kernel))
private def q583xRead30 : Source := (Grid.aux512.psi.pull 2 0x12c96)
private theorem q583xRead30Ok : q583xRead30.Valid 2 Sample.psi :=
  (Grid.certified512.psi.short 2 0x12c96 (by decide +kernel))
private def q583xRead31 : Source := (Grid.aux256.psi.pull 2 0x1d2e9)
private theorem q583xRead31Ok : q583xRead31.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0x1d2e9 (by decide +kernel))
private def q583xRead32 : Source := (Grid.aux768.psi.pull 2 0xb65b)
private theorem q583xRead32Ok : q583xRead32.Valid 2 Sample.psi :=
  (Grid.certified768.psi.short 2 0xb65b (by decide +kernel))
private def q583xRead33 : Source := (Grid.page0.discount.pull 2 0x3d3e9)
private theorem q583xRead33Ok : q583xRead33.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x3d3e9)
private def q583xRead34 : Source := (Grid.page512.discount.pull 2 0x2b55a)
private theorem q583xRead34Ok : q583xRead34.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x2b55a)
private def q583xRead35 : Source := (Grid.page512.discount.pull 2 0x34f9c)
private theorem q583xRead35Ok : q583xRead35.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x34f9c)
private def q583xRead36 : Source := (Grid.page1024.discount.pull 2 0x3e9e5)
private theorem q583xRead36Ok : q583xRead36.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x3e9e5)
def q583xInput : Cubes := ⟨⟨⟨0x040002e8000000000000000000000000040002d000000000,true⟩,⟨0x04000300000000000000000000000000040002e800000000,true⟩⟩,⟨⟨0x04000011a9fbe76c000000000000000004000011a9fbe76c,true⟩,⟨0x04000015c28f5c29000000000000000004000015c28f5c29,true⟩⟩,⟨⟨0x040001bb7c0000000000000000000000040001bb7c000000,true⟩,⟨0x04000276f8000000000000000000000004000276f8000000,true⟩⟩,⟨⟨0x040000e0000000000000000000000000040000e000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q583xLeaf : LeafData := ⟨⟨⟨q583xRead1,q583xRead2⟩,⟨⟨0x04000008b0000000000000000000000004000008a0000000,true⟩,⟨q583xRead3,q583xRead4⟩⟩,⟨⟨0x040001371000000000000000000000000400013630000000,true⟩,⟨q583xRead5,q583xRead6⟩⟩,⟨0x04000bc3c3c3c3be000000000000000004000bc3c3c3c3be,0x04000e7e2519f907000000000000000004000e7e2519f907⟩,⟨q583xRead7,q583xRead8⟩,⟨⟨q583xRead9,⟨q583xRead10,q583xRead11⟩⟩,⟨q583xRead12,⟨q583xRead13,q583xRead14⟩⟩⟩,⟨q583xRead15,q583xRead16⟩,⟨q583xRead17,q583xRead18⟩,⟨⟨0x04000100cef850e0000000000000000004000100f9d0efe5,0x040001012b4a523d000000000000000004000101695a75db⟩,⟨0x0400059a5e8c2ab8000000000000000004000591306ee962,0x040006f9e8c401c00000000000000000040006f038842c78⟩,⟨0x04000067dd9d6225000000000000000004000067dd9d6225,0x04000093c674a873000000000000000004000093c674a873⟩,⟨0x040000f792d332610000000000000000040000f7b0b10dad,true⟩,⟨0x0400011c0580e97200000000000000000400011c0580e972,true⟩⟩⟩,⟨⟨q583xRead19,(some ⟨⟨q583xRead20,⟨q583xRead21,q583xRead22⟩⟩,⟨q583xRead10,q583xRead14⟩,⟨⟨q583xRead9,⟨q583xRead10,q583xRead11⟩⟩,⟨q583xRead12,⟨q583xRead13,q583xRead14⟩⟩⟩⟩)⟩,⟨⟨q583xRead23,q583xRead24⟩,⟨q583xRead25,q583xRead26⟩,q583xRead27,q583xRead28,⟨0x0400010d69cde6ef00000000000000000400010eced1612d,0x0400010eced170530000000000000000040001105b343b5d⟩,⟨0x040001cd30ed18260000000000000000040001c0c53cc99d,0x040001cd30f7fc070000000000000000040001c0c547195a⟩,⟨0x040001d983e2a32a0000000000000000040001cd30edc3c1,0x040001d983ee1e080000000000000000040001cd30f8a7a2⟩⟩,⟨⟨0x04000067dd9d6225000000000000000004000067dd9d6225,0x04000093c674a873000000000000000004000093c674a873,0x04000079fd4fe729000000000000000004000079fd4fe729,0x04000079fd4fe72a000000000000000004000079fd4fe72a⟩,⟨0x040000d3a85045070000000000000000040000d3a8504507,0x040000e4aab318ae0000000000000000040000e4aab318ae,0x040000dc6354d10d0000000000000000040000dc6354d10d,0x040000dc6354d10e0000000000000000040000dc6354d10e⟩,⟨0x040000c0c255f85d0000000000000000040000bc309d8e6c,0x040000c51de65f510000000000000000040000c0c2562669,0x040000c2f6f4b6040000000000000000040000be802b0406,0x040000c2f6f4b6050000000000000000040000be802b0407⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000e1989280350000000000000000040000defe35e6d5,0x040000ebac61e0930000000000000000040000e9d932d57a,0x040000e6bc59c07a0000000000000000040000e484ea1461,0x040000e6bc59c07b0000000000000000040000e484ea1462⟩⟩,⟨0x040001cd30ed18260000000000000000040001c0c53cc99d,0x040001d983ee1e080000000000000000040001cd30f8a7a2,0x040001d35e142e080000000000000000040001c6fda18721,0x040001d35e142e090000000000000000040001c6fda18722⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x04000bc3c3c3c3be000000000000000004000bc3c3c3c3be,0x04000e7e2519f907000000000000000004000e7e2519f907,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,(some ⟨⟨⟨q583xRead29,q583xRead30⟩,⟨q583xRead10,q583xRead14⟩,⟨⟨q583xRead9,⟨q583xRead10,q583xRead11⟩⟩,⟨q583xRead12,⟨q583xRead13,q583xRead14⟩⟩⟩,⟨q583xRead31,q583xRead32⟩,⟨0x040000e61e9635960000000000000000040000e61e963596,0x040000f101291c4a0000000000000000040000f101291c4a⟩⟩,⟨0x040001be9a2ced800000000000000000040001b21a4b7074,0x040001d2fa3788310000000000000000040001c69997d301,0x040001c89007dabd0000000000000000040001bc1d6e6eca,0x040001c89007dabe0000000000000000040001bc1d6e6ecb⟩⟩)⟩
theorem q583xLeafValid : q583xLeaf.Valid 2 := ⟨⟨⟨q583xRead1Ok,q583xRead2Ok⟩,⟨q583xRead3Ok,q583xRead4Ok⟩,⟨q583xRead5Ok,q583xRead6Ok⟩,⟨q583xRead7Ok,q583xRead8Ok⟩,⟨⟨q583xRead9Ok,⟨q583xRead10Ok,q583xRead11Ok⟩⟩,⟨q583xRead12Ok,⟨q583xRead13Ok,q583xRead14Ok⟩⟩⟩,⟨q583xRead15Ok,q583xRead16Ok⟩,⟨q583xRead17Ok,q583xRead18Ok⟩⟩,⟨⟨q583xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q583xRead20Ok,⟨q583xRead21Ok,q583xRead22Ok⟩⟩,⟨q583xRead10Ok,q583xRead14Ok⟩,⟨⟨q583xRead9Ok,⟨q583xRead10Ok,q583xRead11Ok⟩⟩,⟨q583xRead12Ok,⟨q583xRead13Ok,q583xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q583xRead23Ok,q583xRead24Ok⟩,⟨q583xRead25Ok,q583xRead26Ok⟩,q583xRead27Ok,q583xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q583xRead29Ok,q583xRead30Ok⟩,⟨q583xRead10Ok,q583xRead14Ok⟩,⟨⟨q583xRead9Ok,⟨q583xRead10Ok,q583xRead11Ok⟩⟩,⟨q583xRead12Ok,⟨q583xRead13Ok,q583xRead14Ok⟩⟩⟩,⟨q583xRead31Ok,q583xRead32Ok⟩⟩)⟩
def q583xPay : BasicRead := ⟨⟨q583xRead33,q583xRead34⟩,⟨q583xRead35,q583xRead36⟩,(.right ⟨0x04000492700bb09200000000000000000400044345b76d4a,0x040005245365a5530000000000000000040004cc0010e721⟩ ⟨⟨0x040001cd30ed18260000000000000000040001c0c53cc99d,0x040001d983ee1e080000000000000000040001cd30f8a7a2⟩,⟨0x040000269dae5b21000000000000000004000027c84ab6ae,0x0400003fb49c019a0000000000000000040000418d977d1f⟩⟩),⟨0x0400054a6a50b6e900000000000000000400054a6a50b6e9,0x0400054a6a50b6ea00000000000000000400054a6a50b6ea⟩,⟨0x04001249c02ec2480000000000000000040010a6c854830e,0x04001249c02ec2490000000000000000040010a6c854830f⟩⟩
theorem q583xPayValid : q583xPay.Valid 2 := ⟨⟨q583xRead33Ok,q583xRead34Ok⟩,⟨q583xRead35Ok,q583xRead36Ok⟩⟩
theorem q583xCheck : Mixed.Crossing.basic q583xLeaf 2 pMidSeven .long q583xInput q583xPay = true := by decide +kernel
theorem q583xDone  : Solved pMidSeven .long 1 2 q583xInput := Mixed.Crossing.basic_sound q583xLeafValid q583xPayValid q583xCheck
end FreeOrder.FullInfo.Packed.GenSevenLong
