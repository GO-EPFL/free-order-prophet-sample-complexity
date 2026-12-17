import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q5xRead1 : Source := (Grid.page5632.discount.slice 128 1)
private theorem q5xRead1Ok : q5xRead1.Valid 1 Sample.v :=
  (Grid.verified5632.1.slice (i:=128) (m:=1) (by decide +kernel))
private def q5xRead2 : Source := (Grid.page6144.discount.slice 0 1)
private theorem q5xRead2Ok : q5xRead2.Valid 1 Sample.v :=
  (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q5xRead3 : Source := (Grid.page512.discount.slice 49 1)
private theorem q5xRead3Ok : q5xRead3.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=49) (m:=1) (by decide +kernel))
private def q5xRead4 : Source := (Grid.page512.discount.slice 50 1)
private theorem q5xRead4Ok : q5xRead4.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=50) (m:=1) (by decide +kernel))
private def q5xRead5 : Source := (Grid.page1536.discount.slice 99 1)
private theorem q5xRead5Ok : q5xRead5.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=99) (m:=1) (by decide +kernel))
private def q5xRead6 : Source := (Grid.page1536.discount.slice 100 1)
private theorem q5xRead6Ok : q5xRead6.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=100) (m:=1) (by decide +kernel))
private def q5xRead7 : Source := (Grid.page4608.discount.slice 103 1)
private theorem q5xRead7Ok : q5xRead7.Valid 1 Sample.v :=
  (Grid.verified4608.1.slice (i:=103) (m:=1) (by decide +kernel))
private def q5xRead8 : Source := (Grid.page5120.discount.slice 358 1)
private theorem q5xRead8Ok : q5xRead8.Valid 1 Sample.v :=
  (Grid.verified5120.1.slice (i:=358) (m:=1) (by decide +kernel))
private def q5xRead9 : Source := (Grid.aux512.phi.slice 153 1)
private theorem q5xRead9Ok : q5xRead9.Valid 1 Sample.phi :=
  (Grid.certified512.phi.slice (i:=153) (m:=1) (by decide +kernel))
private def q5xRead10 : Source := (Grid.aux512.dphi.slice 153 1)
private theorem q5xRead10Ok : q5xRead10.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=153) (m:=1) (by decide +kernel))
private def q5xRead11 : Source := (Grid.aux512.dphi.slice 154 1)
private theorem q5xRead11Ok : q5xRead11.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=154) (m:=1) (by decide +kernel))
private def q5xRead12 : Source := (Grid.aux1024.phi.slice 24 1)
private theorem q5xRead12Ok : q5xRead12.Valid 1 Sample.phi :=
  (Grid.certified1024.phi.slice (i:=24) (m:=1) (by decide +kernel))
private def q5xRead13 : Source := (Grid.aux1024.dphi.slice 24 1)
private theorem q5xRead13Ok : q5xRead13.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=24) (m:=1) (by decide +kernel))
private def q5xRead14 : Source := (Grid.aux1024.dphi.slice 25 1)
private theorem q5xRead14Ok : q5xRead14.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=25) (m:=1) (by decide +kernel))
private def q5xRead15 : Source := (Grid.aux512.sinc.slice 153 1)
private theorem q5xRead15Ok : q5xRead15.Valid 1 Sample.sinc :=
  (Grid.certified512.sinc.slice (i:=153) (m:=1) (by decide +kernel))
private def q5xRead16 : Source := (Grid.aux1024.sinc.slice 25 1)
private theorem q5xRead16Ok : q5xRead16.Valid 1 Sample.sinc :=
  (Grid.certified1024.sinc.slice (i:=25) (m:=1) (by decide +kernel))
private def q5xRead17 : Source := (Grid.aux512.th.slice 153 1)
private theorem q5xRead17Ok : q5xRead17.Valid 1 Sample.th :=
  (Grid.certified512.th.slice (i:=153) (m:=1) (by decide +kernel))
private def q5xRead18 : Source := (Grid.aux1024.th.slice 25 1)
private theorem q5xRead18Ok : q5xRead18.Valid 1 Sample.th :=
  (Grid.certified1024.th.slice (i:=25) (m:=1) (by decide +kernel))
private def q5xRead19 : Source := (Grid.page5632.discount.slice 320 1)
private theorem q5xRead19Ok : q5xRead19.Valid 1 Sample.v :=
  (Grid.verified5632.1.slice (i:=320) (m:=1) (by decide +kernel))
private def q5xRead20 : Source := (Grid.aux768.phi.slice 78 1)
private theorem q5xRead20Ok : q5xRead20.Valid 1 Sample.phi :=
  (Grid.certified768.phi.slice (i:=78) (m:=1) (by decide +kernel))
private def q5xRead21 : Source := (Grid.aux768.dphi.slice 78 1)
private theorem q5xRead21Ok : q5xRead21.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=78) (m:=1) (by decide +kernel))
private def q5xRead22 : Source := (Grid.aux768.dphi.slice 79 1)
private theorem q5xRead22Ok : q5xRead22.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=79) (m:=1) (by decide +kernel))
private def q5xRead23 : Source := (Grid.page5632.price.slice 128 1)
private theorem q5xRead23Ok : q5xRead23.Valid 1 Sample.U :=
  (Grid.verified5632.2.slice (i:=128) (m:=1) (by decide +kernel))
private def q5xRead24 : Source := (Grid.page6144.price.slice 1 1)
private theorem q5xRead24Ok : q5xRead24.Valid 1 Sample.U :=
  (Grid.verified6144.2.slice (i:=1) (m:=1) (by decide +kernel))
private def q5xRead25 : Source := (Grid.page5632.price.slice 320 1)
private theorem q5xRead25Ok : q5xRead25.Valid 1 Sample.U :=
  (Grid.verified5632.2.slice (i:=320) (m:=1) (by decide +kernel))
private def q5xRead26 : Source := (Grid.page5632.price.slice 321 1)
private theorem q5xRead26Ok : q5xRead26.Valid 1 Sample.U :=
  (Grid.verified5632.2.slice (i:=321) (m:=1) (by decide +kernel))
private def q5xRead27 : Source := (Grid.page0.discount.slice 469 1)
private theorem q5xRead27Ok : q5xRead27.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=469) (m:=1) (by decide +kernel))
private def q5xRead28 : Source := (Grid.page0.discount.slice 210 1)
private theorem q5xRead28Ok : q5xRead28.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=210) (m:=1) (by decide +kernel))
private def q5xRead29 : Source := (Grid.aux768.psi.slice 78 1)
private theorem q5xRead29Ok : q5xRead29.Valid 1 Sample.psi :=
  (Grid.certified768.psi.slice (i:=78) (m:=1) (by decide +kernel))
private def q5xRead30 : Source := (Grid.aux768.psi.slice 79 1)
private theorem q5xRead30Ok : q5xRead30.Valid 1 Sample.psi :=
  (Grid.certified768.psi.slice (i:=79) (m:=1) (by decide +kernel))
private def q5xRead31 : Source := (Grid.aux512.psi.slice 153 1)
private theorem q5xRead31Ok : q5xRead31.Valid 1 Sample.psi :=
  (Grid.certified512.psi.slice (i:=153) (m:=1) (by decide +kernel))
private def q5xRead32 : Source := (Grid.aux1024.psi.slice 25 1)
private theorem q5xRead32Ok : q5xRead32.Valid 1 Sample.psi :=
  (Grid.certified1024.psi.slice (i:=25) (m:=1) (by decide +kernel))
private def q5xRead33 : Source := (Grid.page512.discount.slice 153 1)
private theorem q5xRead33Ok : q5xRead33.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=153) (m:=1) (by decide +kernel))
private def q5xRead34 : Source := (Grid.page1024.discount.slice 24 1)
private theorem q5xRead34Ok : q5xRead34.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=24) (m:=1) (by decide +kernel))
private def q5xRead35 : Source := (Grid.page512.discount.slice 407 1)
private theorem q5xRead35Ok : q5xRead35.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=407) (m:=1) (by decide +kernel))
private def q5xRead36 : Source := (Grid.page1024.discount.slice 502 1)
private theorem q5xRead36Ok : q5xRead36.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=502) (m:=1) (by decide +kernel))
def q5xInput : Cubes := ⟨⟨⟨0x0400016800000000,true⟩,⟨0x0400018000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x04000063d70a3d70,true⟩⟩,⟨⟨0x0400008a9caaaaaa,true⟩,⟨0x040000a7f57fffff,true⟩⟩,⟨⟨0x0400005d18dd8d64,true⟩,⟨0x040000729e084614,true⟩⟩⟩
def q5xLeaf : LeafData := ⟨⟨⟨q5xRead1,q5xRead2⟩,⟨⟨0x0400002310000000,true⟩,⟨q5xRead3,q5xRead4⟩⟩,⟨⟨0x0400006630000000,true⟩,⟨q5xRead5,q5xRead6⟩⟩,⟨0x040002906906906d,0x040003555555555f⟩,⟨q5xRead7,q5xRead8⟩,⟨⟨q5xRead9,⟨q5xRead10,q5xRead11⟩⟩,⟨q5xRead12,⟨q5xRead13,q5xRead14⟩⟩⟩,⟨q5xRead15,q5xRead16⟩,⟨q5xRead17,q5xRead18⟩,⟨⟨0x04000112f169f00b,0x0400011c80a477db⟩,⟨0x04000108ed79ff84,0x0400016725780ba1⟩,⟨0x0400018630c49263,0x040001d8cd45f49d⟩,⟨0x040000e1cb37deb1,true⟩,⟨0x0400009276bd063e,true⟩⟩⟩,⟨⟨q5xRead19,(some ⟨⟨q5xRead20,⟨q5xRead21,q5xRead22⟩⟩,⟨q5xRead10,q5xRead14⟩,⟨⟨q5xRead9,⟨q5xRead10,q5xRead11⟩⟩,⟨q5xRead12,⟨q5xRead13,q5xRead14⟩⟩⟩⟩)⟩,⟨⟨q5xRead23,q5xRead24⟩,⟨q5xRead25,q5xRead26⟩,q5xRead27,q5xRead28,⟨0x04000149870c3255,0x04000153199c40f6⟩,⟨0x04000112ec92f0d4,0x04000112ec96cf86⟩,⟨0x0400011ca9488662,0x0400011ca94cac7f⟩⟩,⟨⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000cbd78967d0,0x040000dc3a296c4a,0x040000d42bad5cc4,0x040000d42bad5cc5⟩,⟨0x04000067a0e452bc,0x0400006d756f8aa7,0x0400006a883b171f,0x0400006a883b1720⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000dc8a812b6a,0x040000e467c353e1,0x040000e08eecd0e3,0x040000e08eecd0e4⟩⟩,⟨0x04000112ec92f0d4,0x0400011ca94cac7f,0x04000117be5a1c39,0x04000117be5a1c3a⟩,⟨0x0400063838874d5e,0x04000846f36df50c,0x040007245da0d24a,0x040007245da0d24b⟩,⟨⟨0x040002906906906d,0x040003555555555f,0x040002e6076b9823,0x040002e6076b9824⟩,⟨0x0400010000000000,0x0400010000000000,0x0400010000000000,0x0400010000000000⟩,0x0400063838874d5e,0x04000846f36df50c⟩⟩,(some ⟨⟨⟨q5xRead29,q5xRead30⟩,⟨q5xRead10,q5xRead14⟩,⟨⟨q5xRead9,⟨q5xRead10,q5xRead11⟩⟩,⟨q5xRead12,⟨q5xRead13,q5xRead14⟩⟩⟩,⟨q5xRead31,q5xRead32⟩,⟨0x040000e0a4a97ba4,0x040000ebc55657f2⟩⟩,⟨0x040001056803ebbe,0x0400011538f024aa,0x0400010d1507f733,0x0400010d1507f734⟩⟩)⟩
theorem q5xLeafValid : q5xLeaf.Valid 1 := ⟨⟨⟨q5xRead1Ok,q5xRead2Ok⟩,⟨q5xRead3Ok,q5xRead4Ok⟩,⟨q5xRead5Ok,q5xRead6Ok⟩,⟨q5xRead7Ok,q5xRead8Ok⟩,⟨⟨q5xRead9Ok,⟨q5xRead10Ok,q5xRead11Ok⟩⟩,⟨q5xRead12Ok,⟨q5xRead13Ok,q5xRead14Ok⟩⟩⟩,⟨q5xRead15Ok,q5xRead16Ok⟩,⟨q5xRead17Ok,q5xRead18Ok⟩⟩,⟨⟨q5xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q5xRead20Ok,⟨q5xRead21Ok,q5xRead22Ok⟩⟩,⟨q5xRead10Ok,q5xRead14Ok⟩,⟨⟨q5xRead9Ok,⟨q5xRead10Ok,q5xRead11Ok⟩⟩,⟨q5xRead12Ok,⟨q5xRead13Ok,q5xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q5xRead23Ok,q5xRead24Ok⟩,⟨q5xRead25Ok,q5xRead26Ok⟩,q5xRead27Ok,q5xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q5xRead29Ok,q5xRead30Ok⟩,⟨q5xRead10Ok,q5xRead14Ok⟩,⟨⟨q5xRead9Ok,⟨q5xRead10Ok,q5xRead11Ok⟩⟩,⟨q5xRead12Ok,⟨q5xRead13Ok,q5xRead14Ok⟩⟩⟩,⟨q5xRead31Ok,q5xRead32Ok⟩⟩)⟩
def q5xPay : BasicRead := ⟨⟨q5xRead33,q5xRead34⟩,⟨q5xRead35,q5xRead36⟩,(.left ⟨0x04000103828eaf09,0x040001459781f703⟩ ⟨⟨0x040000e19c01f5ae,0x040000f1f0fb95a1⟩,⟨0x040000aae41acad5,0x040000d10f7cb041⟩⟩ ⟨⟨0x040000e2edd366a3,0x040001006a08e6dc⟩,⟨0x0400009f9ec87c90,0x040000d031ca2017⟩⟩ ⟨⟨0x040000e4eef5963e,0x0400010c960f6c10⟩,⟨0x04000096ced971ca,0x040000cee21931d0⟩⟩),⟨0x0400046df0f0b458,0x0400046df0f0b459⟩,⟨0x04000414a3ca793c,0x04000414a3ca793d⟩⟩
theorem q5xPayValid : q5xPay.Valid 1 := ⟨⟨q5xRead33Ok,q5xRead34Ok⟩,⟨q5xRead35Ok,q5xRead36Ok⟩⟩
theorem q5xCheck : q5xLeaf.basic 1 p12 .small q5xInput q5xPay = true := by decide +kernel
theorem q5xDone  : Solved p12 .small 75 1 q5xInput := q5xLeafValid.basic q5xPayValid q5xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
