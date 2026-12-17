import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page05
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q195xRead1 : Source := ((Grid.page21504.discount.slice 0 1).append 1 (Grid.page26112.discount.slice 0 1))
private theorem q195xRead1Ok : q195xRead1.Valid 2 Sample.v :=
  ((Grid.verified21504.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified26112.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q195xRead2 : Source := ((Grid.page23040.discount.slice 0 1).append 1 (Grid.page27648.discount.slice 0 1))
private theorem q195xRead2Ok : q195xRead2.Valid 2 Sample.v :=
  ((Grid.verified23040.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified27648.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q195xRead3 : Source := (Grid.page0.discount.pull 2 0x1e12)
private theorem q195xRead3Ok : q195xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x1e12)
private def q195xRead4 : Source := (Grid.page0.discount.pull 2 0x2013)
private theorem q195xRead4Ok : q195xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x2013)
private def q195xRead5 : Source := ((Grid.page8704.discount.slice 349 1).append 1 (Grid.page9216.discount.slice 430 1))
private theorem q195xRead5Ok : q195xRead5.Valid 2 Sample.v :=
  ((Grid.verified8704.1.slice (i:=349) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=430) (m:=1) (by decide +kernel)))
private def q195xRead6 : Source := ((Grid.page8704.discount.slice 350 1).append 1 (Grid.page9216.discount.slice 431 1))
private theorem q195xRead6Ok : q195xRead6.Valid 2 Sample.v :=
  ((Grid.verified8704.1.slice (i:=350) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=431) (m:=1) (by decide +kernel)))
private def q195xRead7 : Source := ((Grid.page19968.discount.slice 46 1).append 1 (Grid.page17408.discount.slice 27 1))
private theorem q195xRead7Ok : q195xRead7.Valid 2 Sample.v :=
  ((Grid.verified19968.1.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.verified17408.1.slice (i:=27) (m:=1) (by decide +kernel)))
private def q195xRead8 : Source := ((Grid.page22016.discount.slice 123 1).append 1 (Grid.page21504.discount.slice 353 1))
private theorem q195xRead8Ok : q195xRead8.Valid 2 Sample.v :=
  ((Grid.verified22016.1.slice (i:=123) (m:=1) (by decide +kernel)).append (Grid.verified21504.1.slice (i:=353) (m:=1) (by decide +kernel)))
private def q195xRead9 : Source := ((Grid.aux768.phi.slice 132 1).append 1 (Grid.aux5632.phi.slice 158 1))
private theorem q195xRead9Ok : q195xRead9.Valid 2 Sample.phi :=
  ((Grid.certified768.phi.slice (i:=132) (m:=1) (by decide +kernel)).append (Grid.certified5632.phi.slice (i:=158) (m:=1) (by decide +kernel)))
private def q195xRead10 : Source := ((Grid.aux768.dphi.slice 132 1).append 1 (Grid.aux5632.dphi.slice 158 1))
private theorem q195xRead10Ok : q195xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified768.dphi.slice (i:=132) (m:=1) (by decide +kernel)).append (Grid.certified5632.dphi.slice (i:=158) (m:=1) (by decide +kernel)))
private def q195xRead11 : Source := ((Grid.aux768.dphi.slice 133 1).append 1 (Grid.aux5632.dphi.slice 159 1))
private theorem q195xRead11Ok : q195xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified768.dphi.slice (i:=133) (m:=1) (by decide +kernel)).append (Grid.certified5632.dphi.slice (i:=159) (m:=1) (by decide +kernel)))
private def q195xRead12 : Source := ((Grid.aux1280.phi.slice 209 1).append 1 (Grid.aux8448.phi.slice 228 1))
private theorem q195xRead12Ok : q195xRead12.Valid 2 Sample.phi :=
  ((Grid.certified1280.phi.slice (i:=209) (m:=1) (by decide +kernel)).append (Grid.certified8448.phi.slice (i:=228) (m:=1) (by decide +kernel)))
private def q195xRead13 : Source := ((Grid.aux1280.dphi.slice 209 1).append 1 (Grid.aux8448.dphi.slice 228 1))
private theorem q195xRead13Ok : q195xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified1280.dphi.slice (i:=209) (m:=1) (by decide +kernel)).append (Grid.certified8448.dphi.slice (i:=228) (m:=1) (by decide +kernel)))
private def q195xRead14 : Source := ((Grid.aux1280.dphi.slice 210 1).append 1 (Grid.aux8448.dphi.slice 229 1))
private theorem q195xRead14Ok : q195xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified1280.dphi.slice (i:=210) (m:=1) (by decide +kernel)).append (Grid.certified8448.dphi.slice (i:=229) (m:=1) (by decide +kernel)))
private def q195xRead15 : Source := ((Grid.aux768.sinc.slice 132 1).append 1 (Grid.aux5632.sinc.slice 158 1))
private theorem q195xRead15Ok : q195xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified768.sinc.slice (i:=132) (m:=1) (by decide +kernel)).append (Grid.certified5632.sinc.slice (i:=158) (m:=1) (by decide +kernel)))
private def q195xRead16 : Source := ((Grid.aux1280.sinc.slice 210 1).append 1 (Grid.aux8448.sinc.slice 229 1))
private theorem q195xRead16Ok : q195xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified1280.sinc.slice (i:=210) (m:=1) (by decide +kernel)).append (Grid.certified8448.sinc.slice (i:=229) (m:=1) (by decide +kernel)))
private def q195xRead17 : Source := ((Grid.aux768.th.slice 132 1).append 1 (Grid.aux5632.th.slice 158 1))
private theorem q195xRead17Ok : q195xRead17.Valid 2 Sample.th :=
  ((Grid.certified768.th.slice (i:=132) (m:=1) (by decide +kernel)).append (Grid.certified5632.th.slice (i:=158) (m:=1) (by decide +kernel)))
private def q195xRead18 : Source := ((Grid.aux1280.th.slice 210 1).append 1 (Grid.aux8448.th.slice 229 1))
private theorem q195xRead18Ok : q195xRead18.Valid 2 Sample.th :=
  ((Grid.certified1280.th.slice (i:=210) (m:=1) (by decide +kernel)).append (Grid.certified8448.th.slice (i:=229) (m:=1) (by decide +kernel)))
private def q195xRead19 : Source := ((Grid.page22016.discount.slice 256 1).append 1 (Grid.page26624.discount.slice 256 1))
private theorem q195xRead19Ok : q195xRead19.Valid 2 Sample.v :=
  ((Grid.verified22016.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified26624.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q195xRead20 : Source := ((Grid.page21504.price.slice 0 1).append 1 (Grid.page26112.price.slice 0 1))
private theorem q195xRead20Ok : q195xRead20.Valid 2 Sample.U :=
  ((Grid.verified21504.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified26112.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q195xRead21 : Source := ((Grid.page23040.price.slice 1 1).append 1 (Grid.page27648.price.slice 1 1))
private theorem q195xRead21Ok : q195xRead21.Valid 2 Sample.U :=
  ((Grid.verified23040.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified27648.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q195xRead22 : Source := ((Grid.page22016.price.slice 256 1).append 1 (Grid.page26624.price.slice 256 1))
private theorem q195xRead22Ok : q195xRead22.Valid 2 Sample.U :=
  ((Grid.verified22016.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified26624.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q195xRead23 : Source := ((Grid.page22016.price.slice 257 1).append 1 (Grid.page26624.price.slice 257 1))
private theorem q195xRead23Ok : q195xRead23.Valid 2 Sample.U :=
  ((Grid.verified22016.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified26624.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q195xRead24 : Source := (Grid.page0.discount.pull 2 0xc475)
private theorem q195xRead24Ok : q195xRead24.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xc475)
private def q195xRead25 : Source := (Grid.page0.discount.pull 2 0x2a22)
private theorem q195xRead25Ok : q195xRead25.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x2a22)
private def q195xRead26 : Source := ((Grid.page512.discount.slice 388 1).append 1 (Grid.page5632.discount.slice 158 1))
private theorem q195xRead26Ok : q195xRead26.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=388) (m:=1) (by decide +kernel)).append (Grid.verified5632.1.slice (i:=158) (m:=1) (by decide +kernel)))
private def q195xRead27 : Source := ((Grid.page1024.discount.slice 465 1).append 1 (Grid.page8192.discount.slice 484 1))
private theorem q195xRead27Ok : q195xRead27.Valid 2 Sample.v :=
  ((Grid.verified1024.1.slice (i:=465) (m:=1) (by decide +kernel)).append (Grid.verified8192.1.slice (i:=484) (m:=1) (by decide +kernel)))
private def q195xRead28 : Source := ((Grid.page512.discount.slice 470 1).append 1 (Grid.page5632.discount.slice 191 1))
private theorem q195xRead28Ok : q195xRead28.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=470) (m:=1) (by decide +kernel)).append (Grid.verified5632.1.slice (i:=191) (m:=1) (by decide +kernel)))
private def q195xRead29 : Source := ((Grid.page1536.discount.slice 77 1).append 1 (Grid.page8704.discount.slice 49 1))
private theorem q195xRead29Ok : q195xRead29.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=77) (m:=1) (by decide +kernel)).append (Grid.verified8704.1.slice (i:=49) (m:=1) (by decide +kernel)))
def q195xInput : Cubes := ⟨⟨⟨0x040006600000000000000000000000000400054000000000,true⟩,⟨0x040006c0000000000000000000000000040005a000000000,true⟩⟩,⟨⟨0x04000001eb851eb80000000000000000040000024dd2f1aa,true⟩,⟨0x040000024dd2f1aa000000000000000004000003126e978e,true⟩⟩,⟨⟨0x0400bc7c0000000000000000000000000400186f80000000,true⟩,⟨0x0400eb5b00000000000000000000000004001e4b60000000,true⟩⟩,⟨⟨0x04000000000000000000000000000000040000e000000000,true⟩,⟨0x04000100000000000000000000000000040000f000000000,true⟩⟩⟩
def q195xLeaf : LeafData := ⟨⟨⟨q195xRead1,q195xRead2⟩,⟨⟨0x04000000f000000000000000000000000400000120000000,true⟩,⟨q195xRead3,q195xRead4⟩⟩,⟨⟨0x0400025ae0000000000000000000000004000235d0000000,true⟩,⟨q195xRead5,q195xRead6⟩⟩,⟨0x04006f1c71c71bac000000000000000004005355555542ab,0x0400855555556b8f000000000000000004006f1c71c71bad⟩,⟨q195xRead7,q195xRead8⟩,⟨⟨q195xRead9,⟨q195xRead10,q195xRead11⟩⟩,⟨q195xRead12,⟨q195xRead13,q195xRead14⟩⟩⟩,⟨q195xRead15,q195xRead16⟩,⟨q195xRead17,q195xRead18⟩,⟨⟨0x040001000184b4830000000000000000040001000152cb44,0x040001000d28315f00000000000000000400010003bbe707⟩,⟨0x040036e13b7a4f2800000000000000000400297288d8a312,0x0400427806eefed400000000000000000400376e65abee65⟩,⟨0x04000001167494c3000000000000000004000008734d3cdf,0x040000015bb32d3a00000000000000000400000a79fe9153⟩,⟨0x040000ff1054b73a0000000000000000040000feda47adc3,true⟩,⟨0x04000a1116f46c660000000000000000040003e25733e988,true⟩⟩⟩,⟨⟨q195xRead19,none⟩,⟨⟨q195xRead20,q195xRead21⟩,⟨q195xRead22,q195xRead23⟩,q195xRead24,q195xRead25,⟨0x040001004cd320a0000000000000000004000100ed371a62,0x040001006fd6c69c00000000000000000400010159b72da1⟩,⟨0x040002d30e133b2f0000000000000000040002abf8019dc0,0x040002d30e2dffc50000000000000000040002abf8199180⟩,⟨0x040002da40c7151c0000000000000000040002bca2aeee55,0x040002da40e262cf0000000000000000040002bca2c8108e⟩⟩,⟨⟨0x04000001167494c3000000000000000004000008734d3cdf,0x040000015bb32d3a00000000000000000400000a79fe9153,0x04000001353fb7110000000000000000040000095ae28440,0x04000001353fb7120000000000000000040000095ae28441⟩,⟨0x04000052194241560000000000000000040000bbbf5e8f77,0x0400006a106e817b0000000000000000040000d1d98f177f,0x0400005d25ac24760000000000000000040000c6dc5fe999,0x0400005d25ac24770000000000000000040000c6dc5fe99a⟩,⟨0x040000fd68e3350f0000000000000000040000f82f9343b3,0x040000fe36cda8440000000000000000040000fa93e138aa,0x040000fdd94ecd9a0000000000000000040000f97ce3b7dd,0x040000fdd94ecd9b0000000000000000040000f97ce3b7de⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000b6bb79ce420000000000000000040000dce2bb4b2f,0x040000d1b78ee9450000000000000000040000eb44308ba0,0x040000c50743fe310000000000000000040000e4c41bda40,0x040000c50743fe320000000000000000040000e4c41bda41⟩⟩,⟨0x040002d30e133b2f0000000000000000040002abf8019dc0,0x040002da40e262cf0000000000000000040002bca2c8108e,0x040002d6ebff34930000000000000000040002b4d6b7aa71,0x040002d6ebff34940000000000000000040002b4d6b7aa72⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x04006f1c71c71bac000000000000000004005355555542ab,0x0400855555556b8f000000000000000004006f1c71c71bad,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,none⟩
theorem q195xLeafValid : q195xLeaf.Valid 2 := ⟨⟨⟨q195xRead1Ok,q195xRead2Ok⟩,⟨q195xRead3Ok,q195xRead4Ok⟩,⟨q195xRead5Ok,q195xRead6Ok⟩,⟨q195xRead7Ok,q195xRead8Ok⟩,⟨⟨q195xRead9Ok,⟨q195xRead10Ok,q195xRead11Ok⟩⟩,⟨q195xRead12Ok,⟨q195xRead13Ok,q195xRead14Ok⟩⟩⟩,⟨q195xRead15Ok,q195xRead16Ok⟩,⟨q195xRead17Ok,q195xRead18Ok⟩⟩,⟨⟨q195xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q195xRead20Ok,q195xRead21Ok⟩,⟨q195xRead22Ok,q195xRead23Ok⟩,q195xRead24Ok,q195xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q195xPay : BasicRead := ⟨⟨q195xRead26,q195xRead27⟩,⟨q195xRead28,q195xRead29⟩,(.left ⟨0x040000303469921400000000000000000400002f939f0983,0x0400003d00da2544000000000000000004000034c9bcdd72⟩ ⟨⟨0x0400011014050cc6000000000000000004000200ca6d9784,0x040001a61ff25568000000000000000004000269b6ffa8e4⟩,⟨0x0400007a34f5042d000000000000000004000043c7f8ffd5,0x040000de43f75697000000000000000004000065a7f96c54⟩⟩ ⟨⟨0x04000117892afe6a0000000000000000040002131390a4d6,0x040002eda8889aef0000000000000000040002eda8889aef⟩,⟨0x0400003500182cb90000000000000000040000316b37a95d,0x040000dbdafae813000000000000000004000060f97a4b20⟩⟩ ⟨⟨0x04000129dadda7d1000000000000000004000217a7fdd50c,0x040002eda8889aef0000000000000000040002eda8889aef⟩,⟨0x0400003500182cb90000000000000000040000316b37a95d,0x040000d5e4564cab00000000000000000400005fd8440659⟩⟩),⟨0x04000122fdb7f79e000000000000000004000347f028752d,0x04000122fdb7f79f000000000000000004000347f028752e⟩,⟨0x04024afc41c4b00100000000000000000400be90f60caa81,0x04024afc41c4b00200000000000000000400be90f60caa82⟩⟩
theorem q195xPayValid : q195xPay.Valid 2 := ⟨⟨q195xRead26Ok,q195xRead27Ok⟩,⟨q195xRead28Ok,q195xRead29Ok⟩⟩
theorem q195xCheck : Mixed.Crossing.basic q195xLeaf 2 pMiddleOne .long q195xInput q195xPay = true := by decide +kernel
theorem q195xDone  : Solved pMiddleOne .long 1 2 q195xInput := Mixed.Crossing.basic_sound q195xLeafValid q195xPayValid q195xCheck
end FreeOrder.FullInfo.Packed.GenOneLong
