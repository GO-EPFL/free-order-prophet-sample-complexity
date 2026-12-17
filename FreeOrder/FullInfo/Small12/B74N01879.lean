import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q2xRead1 : Source := (Grid.page5120.discount.pull 2 0x20100)
private theorem q2xRead1Ok : q2xRead1.Valid 2 Sample.v :=
  (Grid.verified5120.1.pullFull 2 0x20100)
private def q2xRead2 : Source := (Grid.page5632.discount.pull 2 0x10080)
private theorem q2xRead2Ok : q2xRead2.Valid 2 Sample.v :=
  (Grid.verified5632.1.pullFull 2 0x10080)
private def q2xRead3 : Source := (Grid.page512.discount.pull 2 0x2010)
private theorem q2xRead3Ok : q2xRead3.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x2010)
private def q2xRead4 : Source := (Grid.page512.discount.pull 2 0x2211)
private theorem q2xRead4Ok : q2xRead4.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x2211)
private def q2xRead5 : Source := (Grid.page1536.discount.pull 2 0x562b)
private theorem q2xRead5Ok : q2xRead5.Valid 2 Sample.v :=
  (Grid.verified1536.1.pullFull 2 0x562b)
private def q2xRead6 : Source := (Grid.page1536.discount.pull 2 0x582c)
private theorem q2xRead6Ok : q2xRead6.Valid 2 Sample.v :=
  (Grid.verified1536.1.pullFull 2 0x582c)
private def q2xRead7 : Source := (Grid.page4096.discount.pull 2 0x1cf43)
private theorem q2xRead7Ok : q2xRead7.Valid 2 Sample.v :=
  (Grid.verified4096.1.pullFull 2 0x1cf43)
private def q2xRead8 : Source := (Grid.page4608.discount.pull 2 0x341e6)
private theorem q2xRead8Ok : q2xRead8.Valid 2 Sample.v :=
  (Grid.verified4608.1.pullFull 2 0x341e6)
private def q2xRead9 : Source := (Grid.aux512.phi.pull 2 0x1be99)
private theorem q2xRead9Ok : q2xRead9.Valid 2 Sample.phi :=
  (Grid.certified512.phi.short 2 0x1be99 (by decide +kernel))
private def q2xRead10 : Source := (Grid.aux512.dphi.pull 2 0x1be99)
private theorem q2xRead10Ok : q2xRead10.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x1be99 (by decide +kernel))
private def q2xRead11 : Source := (Grid.aux512.dphi.pull 2 0x1c09a)
private theorem q2xRead11Ok : q2xRead11.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x1c09a (by decide +kernel))
private def q2xRead12 : Source := ((Grid.aux768.phi.slice 188 1).append 1 (Grid.aux1024.phi.slice 24 1))
private theorem q2xRead12Ok : q2xRead12.Valid 2 Sample.phi :=
  ((Grid.certified768.phi.slice (i:=188) (m:=1) (by decide +kernel)).append (Grid.certified1024.phi.slice (i:=24) (m:=1) (by decide +kernel)))
private def q2xRead13 : Source := ((Grid.aux768.dphi.slice 188 1).append 1 (Grid.aux1024.dphi.slice 24 1))
private theorem q2xRead13Ok : q2xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified768.dphi.slice (i:=188) (m:=1) (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=24) (m:=1) (by decide +kernel)))
private def q2xRead14 : Source := ((Grid.aux768.dphi.slice 189 1).append 1 (Grid.aux1024.dphi.slice 25 1))
private theorem q2xRead14Ok : q2xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified768.dphi.slice (i:=189) (m:=1) (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=25) (m:=1) (by decide +kernel)))
private def q2xRead15 : Source := (Grid.aux512.sinc.pull 2 0x1be99)
private theorem q2xRead15Ok : q2xRead15.Valid 2 Sample.sinc :=
  (Grid.certified512.sinc.short 2 0x1be99 (by decide +kernel))
private def q2xRead16 : Source := ((Grid.aux768.sinc.slice 189 1).append 1 (Grid.aux1024.sinc.slice 25 1))
private theorem q2xRead16Ok : q2xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified768.sinc.slice (i:=189) (m:=1) (by decide +kernel)).append (Grid.certified1024.sinc.slice (i:=25) (m:=1) (by decide +kernel)))
private def q2xRead17 : Source := (Grid.aux512.th.pull 2 0x1be99)
private theorem q2xRead17Ok : q2xRead17.Valid 2 Sample.th :=
  (Grid.certified512.th.short 2 0x1be99 (by decide +kernel))
private def q2xRead18 : Source := ((Grid.aux768.th.slice 189 1).append 1 (Grid.aux1024.th.slice 25 1))
private theorem q2xRead18Ok : q2xRead18.Valid 2 Sample.th :=
  ((Grid.certified768.th.slice (i:=189) (m:=1) (by decide +kernel)).append (Grid.certified1024.th.slice (i:=25) (m:=1) (by decide +kernel)))
private def q2xRead19 : Source := (Grid.page5120.discount.pull 2 0x381c0)
private theorem q2xRead19Ok : q2xRead19.Valid 2 Sample.v :=
  (Grid.verified5120.1.pullFull 2 0x381c0)
private def q2xRead20 : Source := (Grid.aux768.phi.pull 2 0xec25)
private theorem q2xRead20Ok : q2xRead20.Valid 2 Sample.phi :=
  (Grid.certified768.phi.short 2 0xec25 (by decide +kernel))
private def q2xRead21 : Source := (Grid.aux768.dphi.pull 2 0xec25)
private theorem q2xRead21Ok : q2xRead21.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0xec25 (by decide +kernel))
private def q2xRead22 : Source := (Grid.aux768.dphi.pull 2 0xee26)
private theorem q2xRead22Ok : q2xRead22.Valid 2 Sample.dphi :=
  (Grid.certified768.dphi.short 2 0xee26 (by decide +kernel))
private def q2xRead23 : Source := (Grid.page5120.price.pull 2 0x20100)
private theorem q2xRead23Ok : q2xRead23.Valid 2 Sample.U :=
  (Grid.verified5120.2.pullFull 2 0x20100)
private def q2xRead24 : Source := (Grid.page5632.price.pull 2 0x10281)
private theorem q2xRead24Ok : q2xRead24.Valid 2 Sample.U :=
  (Grid.verified5632.2.pullFull 2 0x10281)
private def q2xRead25 : Source := (Grid.page5120.price.pull 2 0x381c0)
private theorem q2xRead25Ok : q2xRead25.Valid 2 Sample.U :=
  (Grid.verified5120.2.pullFull 2 0x381c0)
private def q2xRead26 : Source := (Grid.page5120.price.pull 2 0x383c1)
private theorem q2xRead26Ok : q2xRead26.Valid 2 Sample.U :=
  (Grid.verified5120.2.pullFull 2 0x383c1)
private def q2xRead27 : Source := (Grid.page0.discount.pull 2 0x3939f)
private theorem q2xRead27Ok : q2xRead27.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x3939f)
private def q2xRead28 : Source := (Grid.page0.discount.pull 2 0x1a4be)
private theorem q2xRead28Ok : q2xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x1a4be)
private def q2xRead29 : Source := (Grid.aux768.psi.pull 2 0xec25)
private theorem q2xRead29Ok : q2xRead29.Valid 2 Sample.psi :=
  (Grid.certified768.psi.short 2 0xec25 (by decide +kernel))
private def q2xRead30 : Source := (Grid.aux768.psi.pull 2 0xee26)
private theorem q2xRead30Ok : q2xRead30.Valid 2 Sample.psi :=
  (Grid.certified768.psi.short 2 0xee26 (by decide +kernel))
private def q2xRead31 : Source := (Grid.aux512.psi.pull 2 0x1be99)
private theorem q2xRead31Ok : q2xRead31.Valid 2 Sample.psi :=
  (Grid.certified512.psi.short 2 0x1be99 (by decide +kernel))
private def q2xRead32 : Source := ((Grid.aux768.psi.slice 189 1).append 1 (Grid.aux1024.psi.slice 25 1))
private theorem q2xRead32Ok : q2xRead32.Valid 2 Sample.psi :=
  ((Grid.certified768.psi.slice (i:=189) (m:=1) (by decide +kernel)).append (Grid.certified1024.psi.slice (i:=25) (m:=1) (by decide +kernel)))
def q2xInput : Cubes := ⟨⟨⟨0x040001500000000000000000000000000400015000000000,true⟩,⟨0x040001680000000000000000000000000400016800000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x04000063d70a3d70000000000000000004000063d70a3d70,true⟩⟩,⟨⟨0x040000994915555400000000000000000400008a9caaaaaa,true⟩,⟨0x040000a7f57fffff00000000000000000400009949155554,true⟩⟩,⟨⟨0x0400005d18dd8d6400000000000000000400005d18dd8d64,true⟩,⟨0x040000729e0846140000000000000000040000729e084614,true⟩⟩⟩
def q2xLeaf : LeafData := ⟨⟨⟨q2xRead1,q2xRead2⟩,⟨⟨0x040000210000000000000000000000000400002100000000,true⟩,⟨q2xRead3,q2xRead4⟩⟩,⟨⟨0x04000062b0000000000000000000000004000062b0000000,true⟩,⟨q2xRead5,q2xRead6⟩⟩,⟨0x040002906906906d0000000000000000040002906906906d,0x040003555555555f0000000000000000040003555555555f⟩,⟨q2xRead7,q2xRead8⟩,⟨⟨q2xRead9,⟨q2xRead10,q2xRead11⟩⟩,⟨q2xRead12,⟨q2xRead13,q2xRead14⟩⟩⟩,⟨q2xRead15,q2xRead16⟩,⟨q2xRead17,q2xRead18⟩,⟨⟨0x04000118178f3d2100000000000000000400011734286f60,0x040001233045a16000000000000000000400012172ef1588⟩,⟨0x040001016718eb3b0000000000000000040001033ea1db7f,0x0400015caf42ca6b00000000000000000400015e884af13b⟩,⟨0x0400018630c492630000000000000000040001ab8ac871b2,0x040001ab8ac871b30000000000000000040001d8cd45f49d⟩,⟨0x040000e46e7c8d130000000000000000040000e3bf8ba36b,true⟩,⟨0x040000926da5168200000000000000000400008beb79aa56,true⟩⟩⟩,⟨⟨q2xRead19,(some ⟨⟨q2xRead20,⟨q2xRead21,q2xRead22⟩⟩,⟨q2xRead10,q2xRead14⟩,⟨⟨q2xRead9,⟨q2xRead10,q2xRead11⟩⟩,⟨q2xRead12,⟨q2xRead13,q2xRead14⟩⟩⟩⟩)⟩,⟨⟨q2xRead23,q2xRead24⟩,⟨q2xRead25,q2xRead26⟩,q2xRead27,q2xRead28,⟨0x04000153199c0b6c000000000000000004000153199c0b6c,0x0400015e467bd78200000000000000000400015e467bd782⟩,⟨0x040001099728628900000000000000000400010997286289,0x04000109972bff1a000000000000000004000109972bff1a⟩,⟨0x04000112ec934582000000000000000004000112ec934582,0x04000112ec972433000000000000000004000112ec972433⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000cbd78967d00000000000000000040000cf89382e15,0x040000d9045612430000000000000000040000dc3a296c4a,0x040000d2723301680000000000000000040000d5ec734e41,0x040000d2723301690000000000000000040000d5ec734e42⟩,⟨0x04000061e6bc6875000000000000000004000061e6bc6875,0x04000067a0e470bd000000000000000004000067a0e470bd,0x04000064c02838c4000000000000000004000064c02838c4,0x04000064c02838c5000000000000000004000064c02838c5⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000d99438e99a0000000000000000040000dc7840209a,0x040000df3e1209810000000000000000040000e202c9cfd1,0x040000dc79347cfa0000000000000000040000df4df050aa,0x040000dc79347cfb0000000000000000040000df4df050ab⟩⟩,⟨0x040001099728628900000000000000000400010997286289,0x04000112ec972433000000000000000004000112ec972433,0x0400010e34a3c28d00000000000000000400010e34a3c28d,0x0400010e34a3c28e00000000000000000400010e34a3c28e⟩,⟨0x040005a9bbca027300000000000000000400063482fc0cee,0x040006d0a38843e600000000000000000400078953a59968,0x04000634b48b15390000000000000000040006d46e82cdf6,0x04000634b48b153a0000000000000000040006d46e82cdf7⟩,⟨⟨0x040002906906906d0000000000000000040002906906906d,0x040003555555555f0000000000000000040003555555555f,0x040002e6076b98230000000000000000040002e6076b9823,0x040002e6076b98240000000000000000040002e6076b9824⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,0x040005a9bbca027300000000000000000400063482fc0cee,0x040006d0a38843e600000000000000000400078953a59968⟩⟩,(some ⟨⟨⟨q2xRead29,q2xRead30⟩,⟨q2xRead10,q2xRead14⟩,⟨⟨q2xRead9,⟨q2xRead10,q2xRead11⟩⟩,⟨q2xRead12,⟨q2xRead13,q2xRead14⟩⟩⟩,⟨q2xRead31,q2xRead32⟩,⟨0x040000e0a4a97ba40000000000000000040000e345890b5f,0x040000e9b1f7946d0000000000000000040000ebc55657f2⟩⟩,⟨0x040000fcb8e26b860000000000000000040000fdcd835559,0x0400010ab4ad69ce00000000000000000400010b8b35d238,0x0400010386984f940000000000000000040001047e010bbd,0x0400010386984f950000000000000000040001047e010bbe⟩⟩)⟩
theorem q2xLeafValid : q2xLeaf.Valid 2 := ⟨⟨⟨q2xRead1Ok,q2xRead2Ok⟩,⟨q2xRead3Ok,q2xRead4Ok⟩,⟨q2xRead5Ok,q2xRead6Ok⟩,⟨q2xRead7Ok,q2xRead8Ok⟩,⟨⟨q2xRead9Ok,⟨q2xRead10Ok,q2xRead11Ok⟩⟩,⟨q2xRead12Ok,⟨q2xRead13Ok,q2xRead14Ok⟩⟩⟩,⟨q2xRead15Ok,q2xRead16Ok⟩,⟨q2xRead17Ok,q2xRead18Ok⟩⟩,⟨⟨q2xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q2xRead20Ok,⟨q2xRead21Ok,q2xRead22Ok⟩⟩,⟨q2xRead10Ok,q2xRead14Ok⟩,⟨⟨q2xRead9Ok,⟨q2xRead10Ok,q2xRead11Ok⟩⟩,⟨q2xRead12Ok,⟨q2xRead13Ok,q2xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q2xRead23Ok,q2xRead24Ok⟩,⟨q2xRead25Ok,q2xRead26Ok⟩,q2xRead27Ok,q2xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q2xRead29Ok,q2xRead30Ok⟩,⟨q2xRead10Ok,q2xRead14Ok⟩,⟨⟨q2xRead9Ok,⟨q2xRead10Ok,q2xRead11Ok⟩⟩,⟨q2xRead12Ok,⟨q2xRead13Ok,q2xRead14Ok⟩⟩⟩,⟨q2xRead31Ok,q2xRead32Ok⟩⟩)⟩
theorem q2xCheck : q2xLeaf.direct 2 p12 .small q2xInput = true := by decide +kernel
theorem q2xDone  : Solved p12 .small 74 2 q2xInput := q2xLeafValid.direct q2xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
