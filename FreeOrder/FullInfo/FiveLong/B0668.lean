import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q668xRead1 : Source := ((Grid.page12800.discount.slice 256 1).append 1 (Grid.page13312.discount.slice 128 1))
private theorem q668xRead1Ok : q668xRead1.Valid 2 Sample.v :=
  ((Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified13312.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q668xRead2 : Source := ((Grid.page13312.discount.slice 128 1).append 1 (Grid.page13824.discount.slice 0 1))
private theorem q668xRead2Ok : q668xRead2.Valid 2 Sample.v :=
  ((Grid.verified13312.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q668xRead3 : Source := (Grid.page0.discount.pull 2 0xa854)
private theorem q668xRead3Ok : q668xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xa854)
private def q668xRead4 : Source := (Grid.page0.discount.pull 2 0xaa55)
private theorem q668xRead4Ok : q668xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xaa55)
private def q668xRead5 : Source := (Grid.page5632.discount.pull 2 0x200f5)
private theorem q668xRead5Ok : q668xRead5.Valid 2 Sample.v :=
  (Grid.verified5632.1.pullFull 2 0x200f5)
private def q668xRead6 : Source := (Grid.page5632.discount.pull 2 0x202f6)
private theorem q668xRead6Ok : q668xRead6.Valid 2 Sample.v :=
  (Grid.verified5632.1.pullFull 2 0x202f6)
private def q668xRead7 : Source := ((Grid.page12288.discount.slice 212 1).append 1 (Grid.page12800.discount.slice 84 1))
private theorem q668xRead7Ok : q668xRead7.Valid 2 Sample.v :=
  ((Grid.verified12288.1.slice (i:=212) (m:=1) (by decide +kernel)).append (Grid.verified12800.1.slice (i:=84) (m:=1) (by decide +kernel)))
private def q668xRead8 : Source := ((Grid.page12800.discount.slice 278 1).append 1 (Grid.page13312.discount.slice 150 1))
private theorem q668xRead8Ok : q668xRead8.Valid 2 Sample.v :=
  ((Grid.verified12800.1.slice (i:=278) (m:=1) (by decide +kernel)).append (Grid.verified13312.1.slice (i:=150) (m:=1) (by decide +kernel)))
private def q668xRead9 : Source := (Grid.aux256.phi.pull 2 0xd269)
private theorem q668xRead9Ok : q668xRead9.Valid 2 Sample.phi :=
  (Grid.certified256.phi.short 2 0xd269 (by decide +kernel))
private def q668xRead10 : Source := (Grid.aux256.dphi.pull 2 0xd269)
private theorem q668xRead10Ok : q668xRead10.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0xd269 (by decide +kernel))
private def q668xRead11 : Source := (Grid.aux256.dphi.pull 2 0xd46a)
private theorem q668xRead11Ok : q668xRead11.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0xd46a (by decide +kernel))
private def q668xRead12 : Source := (Grid.aux512.phi.pull 2 0x562b)
private theorem q668xRead12Ok : q668xRead12.Valid 2 Sample.phi :=
  (Grid.certified512.phi.short 2 0x562b (by decide +kernel))
private def q668xRead13 : Source := (Grid.aux512.dphi.pull 2 0x562b)
private theorem q668xRead13Ok : q668xRead13.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x562b (by decide +kernel))
private def q668xRead14 : Source := (Grid.aux512.dphi.pull 2 0x582c)
private theorem q668xRead14Ok : q668xRead14.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x582c (by decide +kernel))
private def q668xRead15 : Source := (Grid.aux256.sinc.pull 2 0xd269)
private theorem q668xRead15Ok : q668xRead15.Valid 2 Sample.sinc :=
  (Grid.certified256.sinc.short 2 0xd269 (by decide +kernel))
private def q668xRead16 : Source := (Grid.aux512.sinc.pull 2 0x582c)
private theorem q668xRead16Ok : q668xRead16.Valid 2 Sample.sinc :=
  (Grid.certified512.sinc.short 2 0x582c (by decide +kernel))
private def q668xRead17 : Source := (Grid.aux256.th.pull 2 0xd269)
private theorem q668xRead17Ok : q668xRead17.Valid 2 Sample.th :=
  (Grid.certified256.th.short 2 0xd269 (by decide +kernel))
private def q668xRead18 : Source := (Grid.aux512.th.pull 2 0x582c)
private theorem q668xRead18Ok : q668xRead18.Valid 2 Sample.th :=
  (Grid.certified512.th.short 2 0x582c (by decide +kernel))
private def q668xRead19 : Source := ((Grid.page12800.discount.slice 448 1).append 1 (Grid.page13312.discount.slice 320 1))
private theorem q668xRead19Ok : q668xRead19.Valid 2 Sample.v :=
  ((Grid.verified12800.1.slice (i:=448) (m:=1) (by decide +kernel)).append (Grid.verified13312.1.slice (i:=320) (m:=1) (by decide +kernel)))
private def q668xRead20 : Source := (Grid.aux256.phi.pull 2 0x18ac5)
private theorem q668xRead20Ok : q668xRead20.Valid 2 Sample.phi :=
  (Grid.certified256.phi.short 2 0x18ac5 (by decide +kernel))
private def q668xRead21 : Source := (Grid.aux256.dphi.pull 2 0x18ac5)
private theorem q668xRead21Ok : q668xRead21.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x18ac5 (by decide +kernel))
private def q668xRead22 : Source := (Grid.aux256.dphi.pull 2 0x18cc6)
private theorem q668xRead22Ok : q668xRead22.Valid 2 Sample.dphi :=
  (Grid.certified256.dphi.short 2 0x18cc6 (by decide +kernel))
private def q668xRead23 : Source := ((Grid.page12800.price.slice 256 1).append 1 (Grid.page13312.price.slice 128 1))
private theorem q668xRead23Ok : q668xRead23.Valid 2 Sample.U :=
  ((Grid.verified12800.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified13312.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q668xRead24 : Source := ((Grid.page13312.price.slice 129 1).append 1 (Grid.page13824.price.slice 1 1))
private theorem q668xRead24Ok : q668xRead24.Valid 2 Sample.U :=
  ((Grid.verified13312.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified13824.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q668xRead25 : Source := ((Grid.page12800.price.slice 448 1).append 1 (Grid.page13312.price.slice 320 1))
private theorem q668xRead25Ok : q668xRead25.Valid 2 Sample.U :=
  ((Grid.verified12800.2.slice (i:=448) (m:=1) (by decide +kernel)).append (Grid.verified13312.2.slice (i:=320) (m:=1) (by decide +kernel)))
private def q668xRead26 : Source := ((Grid.page12800.price.slice 449 1).append 1 (Grid.page13312.price.slice 321 1))
private theorem q668xRead26Ok : q668xRead26.Valid 2 Sample.U :=
  ((Grid.verified12800.2.slice (i:=449) (m:=1) (by decide +kernel)).append (Grid.verified13312.2.slice (i:=321) (m:=1) (by decide +kernel)))
private def q668xRead27 : Source := (Grid.page0.discount.pull 2 0x35ba3)
private theorem q668xRead27Ok : q668xRead27.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x35ba3)
private def q668xRead28 : Source := (Grid.page0.discount.slice 153 2)
private theorem q668xRead28Ok : q668xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.slice (i:=153) (m:=2) (by decide +kernel))
private def q668xRead29 : Source := (Grid.aux256.psi.pull 2 0x18ac5)
private theorem q668xRead29Ok : q668xRead29.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0x18ac5 (by decide +kernel))
private def q668xRead30 : Source := (Grid.aux256.psi.pull 2 0x18cc6)
private theorem q668xRead30Ok : q668xRead30.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0x18cc6 (by decide +kernel))
private def q668xRead31 : Source := (Grid.aux256.psi.pull 2 0xd269)
private theorem q668xRead31Ok : q668xRead31.Valid 2 Sample.psi :=
  (Grid.certified256.psi.short 2 0xd269 (by decide +kernel))
private def q668xRead32 : Source := (Grid.aux512.psi.pull 2 0x582c)
private theorem q668xRead32Ok : q668xRead32.Valid 2 Sample.psi :=
  (Grid.certified512.psi.short 2 0x582c (by decide +kernel))
private def q668xRead33 : Source := (Grid.page0.discount.pull 2 0x2d369)
private theorem q668xRead33Ok : q668xRead33.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x2d369)
private def q668xRead34 : Source := (Grid.page512.discount.pull 2 0x562b)
private theorem q668xRead34Ok : q668xRead34.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x562b)
private def q668xRead35 : Source := (Grid.page512.discount.pull 2 0x1288d)
private theorem q668xRead35Ok : q668xRead35.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x1288d)
private def q668xRead36 : Source := ((Grid.page512.discount.slice 503 1).append 1 (Grid.page1024.discount.slice 1 1))
private theorem q668xRead36Ok : q668xRead36.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=503) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=1) (m:=1) (by decide +kernel)))
def q668xInput : Cubes := ⟨⟨⟨0x040003480000000000000000000000000400033000000000,true⟩,⟨0x040003600000000000000000000000000400034800000000,true⟩⟩,⟨⟨0x0400000ac083126e00000000000000000400000ac083126e,true⟩,⟨0x0400000e147ae14800000000000000000400000e147ae148,true⟩⟩,⟨⟨0x040002193a0000000000000000000000040002193a000000,true⟩,⟨0x04000276f8000000000000000000000004000276f8000000,true⟩⟩,⟨⟨0x040000e0000000000000000000000000040000e000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q668xLeaf : LeafData := ⟨⟨⟨q668xRead1,q668xRead2⟩,⟨⟨0x040000054000000000000000000000000400000540000000,true⟩,⟨q668xRead3,q668xRead4⟩⟩,⟨⟨0x040001700000000000000000000000000400016f50000000,true⟩,⟨q668xRead5,q668xRead6⟩⟩,⟨0x0400122e8ba2e85000000000000000000400122e8ba2e850,0x040017cf3cf3d08d0000000000000000040017cf3cf3d08d⟩,⟨q668xRead7,q668xRead8⟩,⟨⟨q668xRead9,⟨q668xRead10,q668xRead11⟩⟩,⟨q668xRead12,⟨q668xRead13,q668xRead14⟩⟩⟩,⟨q668xRead15,q668xRead16⟩,⟨q668xRead17,q668xRead18⟩,⟨⟨0x040001005ba7a3d90000000000000000040001006e96b7c4,0x04000100799c715300000000000000000400010092bf4543⟩,⟨0x040008ce253e6e700000000000000000040008c4d40ef178,0x04000b97fb076ef7000000000000000004000b8d3a963ecc⟩,⟨0x04000067dd9d6225000000000000000004000067dd9d6225,0x04000079fd4fe72a000000000000000004000079fd4fe72a⟩,⟨0x040000facc7810060000000000000000040000fad8c1f7a0,true⟩,⟨0x0400011c1920af5900000000000000000400011c1920af59,true⟩⟩⟩,⟨⟨q668xRead19,(some ⟨⟨q668xRead20,⟨q668xRead21,q668xRead22⟩⟩,⟨q668xRead10,q668xRead14⟩,⟨⟨q668xRead9,⟨q668xRead10,q668xRead11⟩⟩,⟨q668xRead12,⟨q668xRead13,q668xRead14⟩⟩⟩⟩)⟩,⟨⟨q668xRead23,q668xRead24⟩,⟨q668xRead25,q668xRead26⟩,q668xRead27,q668xRead28,⟨0x0400010911f8d9d2000000000000000004000109ff1954d0,0x04000109ff19601800000000000000000400010b0572f23c⟩,⟨0x040001fd920e73950000000000000000040001f1bcaa551d,0x040001fd921bbf0b0000000000000000040001f1bcb70455⟩,⟨0x040002092dff6a2c0000000000000000040001fd920f24c7,0x040002092e0d52790000000000000000040001fd921c703d⟩⟩,⟨⟨0x04000067dd9d6225000000000000000004000067dd9d6225,0x04000079fd4fe72a000000000000000004000079fd4fe72a,0x04000070334e7610000000000000000004000070334e7610,0x04000070334e7611000000000000000004000070334e7611⟩,⟨0x040000e1708289740000000000000000040000e170828974,0x040000eb439d48280000000000000000040000eb439d4828,0x040000e67e672af30000000000000000040000e67e672af3,0x040000e67e672af40000000000000000040000e67e672af4⟩,⟨0x040000d0e57e32e00000000000000000040000cd2f91b4a2,0x040000d464cad7e00000000000000000040000d0e57e5c9c,0x040000d2abeaf2df0000000000000000040000cf116811da,0x040000d2abeaf2e00000000000000000040000cf116811db⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000ea4c31df740000000000000000040000e85c901e63,0x040000eed945b1210000000000000000040000ed494668e0,0x040000eca365a6dc0000000000000000040000eae4677818,0x040000eca365a6dd0000000000000000040000eae4677819⟩⟩,⟨0x040001fd920e73950000000000000000040001f1bcaa551d,0x040002092e0d52790000000000000000040001fd921c703d,0x0400020367adc4780000000000000000040001f7ae1dc9fc,0x0400020367adc4790000000000000000040001f7ae1dc9fd⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x0400122e8ba2e85000000000000000000400122e8ba2e850,0x040017cf3cf3d08d0000000000000000040017cf3cf3d08d,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,(some ⟨⟨⟨q668xRead29,q668xRead30⟩,⟨q668xRead10,q668xRead14⟩,⟨⟨q668xRead9,⟨q668xRead10,q668xRead11⟩⟩,⟨q668xRead12,⟨q668xRead13,q668xRead14⟩⟩⟩,⟨q668xRead31,q668xRead32⟩,⟨0x040000ef0a4f03000000000000000000040000ef0a4f0300,0x040000f4e24aa1d90000000000000000040000f4e24aa1d9⟩⟩,⟨0x040001f49c2dbc3f0000000000000000040001e89ea47b36,0x040002048937b44e0000000000000000040001f8d5a95800,0x040001fc72c7b2920000000000000000040001f09846aad8,0x040001fc72c7b2930000000000000000040001f09846aad9⟩⟩)⟩
theorem q668xLeafValid : q668xLeaf.Valid 2 := ⟨⟨⟨q668xRead1Ok,q668xRead2Ok⟩,⟨q668xRead3Ok,q668xRead4Ok⟩,⟨q668xRead5Ok,q668xRead6Ok⟩,⟨q668xRead7Ok,q668xRead8Ok⟩,⟨⟨q668xRead9Ok,⟨q668xRead10Ok,q668xRead11Ok⟩⟩,⟨q668xRead12Ok,⟨q668xRead13Ok,q668xRead14Ok⟩⟩⟩,⟨q668xRead15Ok,q668xRead16Ok⟩,⟨q668xRead17Ok,q668xRead18Ok⟩⟩,⟨⟨q668xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q668xRead20Ok,⟨q668xRead21Ok,q668xRead22Ok⟩⟩,⟨q668xRead10Ok,q668xRead14Ok⟩,⟨⟨q668xRead9Ok,⟨q668xRead10Ok,q668xRead11Ok⟩⟩,⟨q668xRead12Ok,⟨q668xRead13Ok,q668xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q668xRead23Ok,q668xRead24Ok⟩,⟨q668xRead25Ok,q668xRead26Ok⟩,q668xRead27Ok,q668xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q668xRead29Ok,q668xRead30Ok⟩,⟨q668xRead10Ok,q668xRead14Ok⟩,⟨⟨q668xRead9Ok,⟨q668xRead10Ok,q668xRead11Ok⟩⟩,⟨q668xRead12Ok,⟨q668xRead13Ok,q668xRead14Ok⟩⟩⟩,⟨q668xRead31Ok,q668xRead32Ok⟩⟩)⟩
def q668xPay : BasicRead := ⟨⟨q668xRead33,q668xRead34⟩,⟨q668xRead35,q668xRead36⟩,(.right ⟨0x0400061501e038e50000000000000000040005a8b71794e8,0x040006d37bf561f000000000000000000400065ab963c9cf⟩ ⟨⟨0x040001fd920e73950000000000000000040001f1bcaa551d,0x040002092e0d52790000000000000000040001fd921c703d⟩,⟨0x04000022cd12cffe000000000000000004000023a2f2a3ea,0x04000031714a394d000000000000000004000032aa63094a⟩⟩),⟨0x040007e35ba4368d0000000000000000040007e35ba4368d,0x040007e35ba4368e0000000000000000040007e35ba4368e⟩,⟨0x04001a9be834f90100000000000000000400183a4fdcf5fb,0x04001a9be834f90200000000000000000400183a4fdcf5fc⟩⟩
theorem q668xPayValid : q668xPay.Valid 2 := ⟨⟨q668xRead33Ok,q668xRead34Ok⟩,⟨q668xRead35Ok,q668xRead36Ok⟩⟩
theorem q668xCheck : Mixed.Crossing.basic q668xLeaf 2 pMidFive .long q668xInput q668xPay = true := by decide +kernel
theorem q668xDone  : Solved pMidFive .long 1 2 q668xInput := Mixed.Crossing.basic_sound q668xLeafValid q668xPayValid q668xCheck
end FreeOrder.FullInfo.Packed.GenFiveLong
