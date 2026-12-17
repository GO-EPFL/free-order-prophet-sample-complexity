import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q100xRead1 : Source := ((Grid.page23040.discount.slice 0 1).append 1 (Grid.page24576.discount.slice 0 1))
private theorem q100xRead1Ok : q100xRead1.Valid 2 Sample.v :=
  ((Grid.verified23040.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q100xRead2 : Source := ((Grid.page24576.discount.slice 0 1).append 1 (Grid.page25088.discount.slice 256 1))
private theorem q100xRead2Ok : q100xRead2.Valid 2 Sample.v :=
  ((Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified25088.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q100xRead3 : Source := (Grid.page0.discount.pull 2 0x1406)
private theorem q100xRead3Ok : q100xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x1406)
private def q100xRead4 : Source := (Grid.page0.discount.pull 2 0x1607)
private theorem q100xRead4Ok : q100xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x1607)
private def q100xRead5 : Source := ((Grid.page11264.discount.slice 37 1).append 1 (Grid.page10240.discount.slice 235 1))
private theorem q100xRead5Ok : q100xRead5.Valid 2 Sample.v :=
  ((Grid.verified11264.1.slice (i:=37) (m:=1) (by decide +kernel)).append (Grid.verified10240.1.slice (i:=235) (m:=1) (by decide +kernel)))
private def q100xRead6 : Source := ((Grid.page11264.discount.slice 38 1).append 1 (Grid.page10240.discount.slice 236 1))
private theorem q100xRead6Ok : q100xRead6.Valid 2 Sample.v :=
  ((Grid.verified11264.1.slice (i:=38) (m:=1) (by decide +kernel)).append (Grid.verified10240.1.slice (i:=236) (m:=1) (by decide +kernel)))
private def q100xRead7 : Source := ((Grid.page20992.discount.slice 495 1).append 1 (Grid.page19456.discount.slice 487 1))
private theorem q100xRead7Ok : q100xRead7.Valid 2 Sample.v :=
  ((Grid.verified20992.1.slice (i:=495) (m:=1) (by decide +kernel)).append (Grid.verified19456.1.slice (i:=487) (m:=1) (by decide +kernel)))
private def q100xRead8 : Source := ((Grid.page23552.discount.slice 435 1).append 1 (Grid.page23040.discount.slice 363 1))
private theorem q100xRead8Ok : q100xRead8.Valid 2 Sample.v :=
  ((Grid.verified23552.1.slice (i:=435) (m:=1) (by decide +kernel)).append (Grid.verified23040.1.slice (i:=363) (m:=1) (by decide +kernel)))
private def q100xRead9 : Source := ((Grid.aux512.phi.slice 76 1).append 1 (Grid.aux1792.phi.slice 148 1))
private theorem q100xRead9Ok : q100xRead9.Valid 2 Sample.phi :=
  ((Grid.certified512.phi.slice (i:=76) (m:=1) (by decide +kernel)).append (Grid.certified1792.phi.slice (i:=148) (m:=1) (by decide +kernel)))
private def q100xRead10 : Source := ((Grid.aux512.dphi.slice 76 1).append 1 (Grid.aux1792.dphi.slice 148 1))
private theorem q100xRead10Ok : q100xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=76) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.slice (i:=148) (m:=1) (by decide +kernel)))
private def q100xRead11 : Source := ((Grid.aux512.dphi.slice 77 1).append 1 (Grid.aux1792.dphi.slice 149 1))
private theorem q100xRead11Ok : q100xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=77) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.slice (i:=149) (m:=1) (by decide +kernel)))
private def q100xRead12 : Source := ((Grid.aux1536.phi.slice 16 1).append 1 (Grid.aux4608.phi.slice 24 1))
private theorem q100xRead12Ok : q100xRead12.Valid 2 Sample.phi :=
  ((Grid.certified1536.phi.slice (i:=16) (m:=1) (by decide +kernel)).append (Grid.certified4608.phi.slice (i:=24) (m:=1) (by decide +kernel)))
private def q100xRead13 : Source := ((Grid.aux1536.dphi.slice 16 1).append 1 (Grid.aux4608.dphi.slice 24 1))
private theorem q100xRead13Ok : q100xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified1536.dphi.slice (i:=16) (m:=1) (by decide +kernel)).append (Grid.certified4608.dphi.slice (i:=24) (m:=1) (by decide +kernel)))
private def q100xRead14 : Source := ((Grid.aux1536.dphi.slice 17 1).append 1 (Grid.aux4608.dphi.slice 25 1))
private theorem q100xRead14Ok : q100xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified1536.dphi.slice (i:=17) (m:=1) (by decide +kernel)).append (Grid.certified4608.dphi.slice (i:=25) (m:=1) (by decide +kernel)))
private def q100xRead15 : Source := ((Grid.aux512.sinc.slice 76 1).append 1 (Grid.aux1792.sinc.slice 148 1))
private theorem q100xRead15Ok : q100xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified512.sinc.slice (i:=76) (m:=1) (by decide +kernel)).append (Grid.certified1792.sinc.slice (i:=148) (m:=1) (by decide +kernel)))
private def q100xRead16 : Source := ((Grid.aux1536.sinc.slice 17 1).append 1 (Grid.aux4608.sinc.slice 25 1))
private theorem q100xRead16Ok : q100xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified1536.sinc.slice (i:=17) (m:=1) (by decide +kernel)).append (Grid.certified4608.sinc.slice (i:=25) (m:=1) (by decide +kernel)))
private def q100xRead17 : Source := ((Grid.aux512.th.slice 76 1).append 1 (Grid.aux1792.th.slice 148 1))
private theorem q100xRead17Ok : q100xRead17.Valid 2 Sample.th :=
  ((Grid.certified512.th.slice (i:=76) (m:=1) (by decide +kernel)).append (Grid.certified1792.th.slice (i:=148) (m:=1) (by decide +kernel)))
private def q100xRead18 : Source := ((Grid.aux1536.th.slice 17 1).append 1 (Grid.aux4608.th.slice 25 1))
private theorem q100xRead18Ok : q100xRead18.Valid 2 Sample.th :=
  ((Grid.certified1536.th.slice (i:=17) (m:=1) (by decide +kernel)).append (Grid.certified4608.th.slice (i:=25) (m:=1) (by decide +kernel)))
private def q100xRead19 : Source := ((Grid.page23552.discount.slice 256 1).append 1 (Grid.page24576.discount.slice 384 1))
private theorem q100xRead19Ok : q100xRead19.Valid 2 Sample.v :=
  ((Grid.verified23552.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified24576.1.slice (i:=384) (m:=1) (by decide +kernel)))
private def q100xRead20 : Source := ((Grid.page23040.price.slice 0 1).append 1 (Grid.page24576.price.slice 0 1))
private theorem q100xRead20Ok : q100xRead20.Valid 2 Sample.U :=
  ((Grid.verified23040.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified24576.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q100xRead21 : Source := ((Grid.page24576.price.slice 1 1).append 1 (Grid.page25088.price.slice 257 1))
private theorem q100xRead21Ok : q100xRead21.Valid 2 Sample.U :=
  ((Grid.verified24576.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified25088.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q100xRead22 : Source := ((Grid.page23552.price.slice 256 1).append 1 (Grid.page24576.price.slice 384 1))
private theorem q100xRead22Ok : q100xRead22.Valid 2 Sample.U :=
  ((Grid.verified23552.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified24576.2.slice (i:=384) (m:=1) (by decide +kernel)))
private def q100xRead23 : Source := ((Grid.page23552.price.slice 257 1).append 1 (Grid.page24576.price.slice 385 1))
private theorem q100xRead23Ok : q100xRead23.Valid 2 Sample.U :=
  ((Grid.verified23552.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified24576.2.slice (i:=385) (m:=1) (by decide +kernel)))
private def q100xRead24 : Source := (Grid.page0.discount.pull 2 0x5e25)
private theorem q100xRead24Ok : q100xRead24.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x5e25)
private def q100xRead25 : Source := (Grid.page0.discount.pull 2 0x1a09)
private theorem q100xRead25Ok : q100xRead25.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x1a09)
private def q100xRead26 : Source := ((Grid.page512.discount.slice 76 1).append 1 (Grid.page1536.discount.slice 404 1))
private theorem q100xRead26Ok : q100xRead26.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=76) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=404) (m:=1) (by decide +kernel)))
private def q100xRead27 : Source := ((Grid.page1536.discount.slice 16 1).append 1 (Grid.page4608.discount.slice 24 1))
private theorem q100xRead27Ok : q100xRead27.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=16) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=24) (m:=1) (by decide +kernel)))
private def q100xRead28 : Source := ((Grid.page512.discount.slice 98 1).append 1 (Grid.page1536.discount.slice 426 1))
private theorem q100xRead28Ok : q100xRead28.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=98) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=426) (m:=1) (by decide +kernel)))
private def q100xRead29 : Source := ((Grid.page1536.discount.slice 55 1).append 1 (Grid.page4608.discount.slice 70 1))
private theorem q100xRead29Ok : q100xRead29.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=55) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=70) (m:=1) (by decide +kernel)))
def q100xInput : Cubes := ⟨⟨⟨0x04000600000000000000000000000000040005a000000000,true⟩,⟨0x040006300000000000000000000000000400060000000000,true⟩⟩,⟨⟨0x0400000147ae147b000000000000000004000000c49ba5e3,true⟩,⟨0x0400000189374bc70000000000000000040000010624dd2f,true⟩⟩,⟨⟨0x04005ebe00000000000000000000000004002fdf00000000,true⟩,⟨0x0400bc7c00000000000000000000000004005ebe00000000,true⟩⟩,⟨⟨0x040000a0000000000000000000000000040000c000000000,true⟩,⟨0x040000c0000000000000000000000000040000e000000000,true⟩⟩⟩
def q100xLeaf : LeafData := ⟨⟨⟨q100xRead1,q100xRead2⟩,⟨⟨0x04000000a000000000000000000000000400000060000000,true⟩,⟨q100xRead3,q100xRead4⟩⟩,⟨⟨0x0400028eb00000000000000000000000040002c250000000,true⟩,⟨q100xRead5,q100xRead6⟩⟩,⟨0x0400a6aaaaaa855700000000000000000400fa0000001964,0x0400c7ffffffed41000000000000000004014d555555e3b2⟩,⟨q100xRead7,q100xRead8⟩,⟨⟨q100xRead9,⟨q100xRead10,q100xRead11⟩⟩,⟨q100xRead12,⟨q100xRead13,q100xRead14⟩⟩⟩,⟨q100xRead15,q100xRead16⟩,⟨q100xRead17,q100xRead18⟩,⟨⟨0x0400010000b6b8ca000000000000000004000100008961d8,0x0400010003ddb3bb00000000000000000400010001d1adf8⟩,⟨0x040052ccf3ec05de000000000000000004007c6ffc00a610,0x040063cb64845a9500000000000000000400a65095437206⟩,⟨0x040000015bb32d39000000000000000004000002b3bad809,0x04000002b3bad80a00000000000000000400000559028713⟩,⟨0x040000ff5de2013a0000000000000000040000ff9e87c30d,true⟩,⟨0x0400099e620757ca0000000000000000040006e073bb5572,true⟩⟩⟩,⟨⟨q100xRead19,none⟩,⟨⟨q100xRead20,q100xRead21⟩,⟨q100xRead22,q100xRead23⟩,q100xRead24,q100xRead25,⟨0x0400010086f37650000000000000000004000100a2d9e5f5,0x04000100a2d9e733000000000000000004000100ed371c15⟩,⟨0x040002c968bddfcc0000000000000000040002bca2ae9ac4,0x040002c968d7eec50000000000000000040002bca2c7bcfd⟩,⟨0x040002ce93ffa23c0000000000000000040002c968be22b0,0x040002ce941a12390000000000000000040002c968d831a9⟩⟩,⟨⟨0x040000015bb32d39000000000000000004000002b3bad809,0x04000002b3bad80a00000000000000000400000559028713,0x04000001cec80d460000000000000000040000039712a8aa,0x04000001cec80d470000000000000000040000039712a8ab⟩,⟨0x0400007822fd63fb0000000000000000040000b9a55eb562,0x040000adb60cf5dd0000000000000000040000dfda15c834,0x0400008fe94d6f870000000000000000040000ccdeb4a469,0x0400008fe94d6f880000000000000000040000ccdeb4a46a⟩,⟨0x040000fc3f99367c0000000000000000040000fa93e12efb,0x040000fce1cca40d0000000000000000040000fc3f993da8,0x040000fc94656f200000000000000000040000fb7d06798c,0x040000fc94656f210000000000000000040000fb7d06798d⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000ae7b35496f0000000000000000040000becdb93d7f,0x040000d648045ec20000000000000000040000e4d859012b,0x040000c1ff1cd7500000000000000000040000d302fd496c,0x040000c1ff1cd7510000000000000000040000d302fd496d⟩⟩,⟨0x040002c968bddfcc0000000000000000040002bca2ae9ac4,0x040002ce941a12390000000000000000040002c968d831a9,0x040002cc15f2690c0000000000000000040002c375b6b785,0x040002cc15f2690d0000000000000000040002c375b6b786⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x0400a6aaaaaa855700000000000000000400fa0000001964,0x0400c7ffffffed41000000000000000004014d555555e3b2,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,none⟩
theorem q100xLeafValid : q100xLeaf.Valid 2 := ⟨⟨⟨q100xRead1Ok,q100xRead2Ok⟩,⟨q100xRead3Ok,q100xRead4Ok⟩,⟨q100xRead5Ok,q100xRead6Ok⟩,⟨q100xRead7Ok,q100xRead8Ok⟩,⟨⟨q100xRead9Ok,⟨q100xRead10Ok,q100xRead11Ok⟩⟩,⟨q100xRead12Ok,⟨q100xRead13Ok,q100xRead14Ok⟩⟩⟩,⟨q100xRead15Ok,q100xRead16Ok⟩,⟨q100xRead17Ok,q100xRead18Ok⟩⟩,⟨⟨q100xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q100xRead20Ok,q100xRead21Ok⟩,⟨q100xRead22Ok,q100xRead23Ok⟩,q100xRead24Ok,q100xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q100xPay : BasicRead := ⟨⟨q100xRead26,q100xRead27⟩,⟨q100xRead28,q100xRead29⟩,(.left ⟨0x0400002cf3c6320d00000000000000000400002bd6a1d265,0x04000034fbc350190000000000000000040000310ea7bacd⟩ ⟨⟨0x0400011291ab404c000000000000000004000180d12d1d08,0x0400018c62d47e6600000000000000000400021a75052184⟩,⟨0x040000901a402e3100000000000000000400005bb0ed55bd,0x040000dee4b6b7b00000000000000000040000a1d2e2ff0c⟩⟩ ⟨⟨0x0400011ccfae626e000000000000000004000197970fe125,0x040002846ff4c2910000000000000000040002eda8889aef⟩,⟨0x0400004dd59f60a30000000000000000040000374d3c011d,0x040000dbb0a0e8eb00000000000000000400009991cac482⟩⟩ ⟨⟨0x04000137a6b267ca0000000000000000040001a767e5ae6c,0x040002eda8889aef0000000000000000040002eda8889aef⟩,⟨0x0400003db5ea05e10000000000000000040000374d3c011d,0x040000d335419001000000000000000004000094119aa7d2⟩⟩),⟨0x04000179fe7928e300000000000000000400032b95334641,0x04000179fe7928e400000000000000000400032b95334642⟩,⟨0x0401936dc331e0cd000000000000000004011545b3017fbe,0x0401936dc331e0ce000000000000000004011545b3017fbf⟩⟩
theorem q100xPayValid : q100xPay.Valid 2 := ⟨⟨q100xRead26Ok,q100xRead27Ok⟩,⟨q100xRead28Ok,q100xRead29Ok⟩⟩
theorem q100xCheck : Mixed.Crossing.basic q100xLeaf 2 pMiddleZero .long q100xInput q100xPay = true := by decide +kernel
theorem q100xDone  : Solved pMiddleZero .long 1 2 q100xInput := Mixed.Crossing.basic_sound q100xLeafValid q100xPayValid q100xCheck
end FreeOrder.FullInfo.Packed.GenZeroLong
