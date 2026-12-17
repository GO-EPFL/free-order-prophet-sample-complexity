import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q97xRead1 : Source := (Grid.page12288.discount.slice 0 1)
private theorem q97xRead1Ok : q97xRead1.Valid 1 Sample.v :=
  (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q97xRead2 : Source := (Grid.page13824.discount.slice 0 1)
private theorem q97xRead2Ok : q97xRead2.Valid 1 Sample.v :=
  (Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q97xRead3 : Source := (Grid.page1024.discount.slice 305 1)
private theorem q97xRead3Ok : q97xRead3.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=305) (m:=1) (by decide +kernel))
private def q97xRead4 : Source := (Grid.page1024.discount.slice 306 1)
private theorem q97xRead4Ok : q97xRead4.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=306) (m:=1) (by decide +kernel))
private def q97xRead5 : Source := (Grid.page1024.discount.slice 13 1)
private theorem q97xRead5Ok : q97xRead5.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=13) (m:=1) (by decide +kernel))
private def q97xRead6 : Source := (Grid.page1024.discount.slice 14 1)
private theorem q97xRead6Ok : q97xRead6.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=14) (m:=1) (by decide +kernel))
private def q97xRead7 : Source := (Grid.page8704.discount.slice 131 1)
private theorem q97xRead7Ok : q97xRead7.Valid 1 Sample.v :=
  (Grid.verified8704.1.slice (i:=131) (m:=1) (by decide +kernel))
private def q97xRead8 : Source := (Grid.page11776.discount.slice 81 1)
private theorem q97xRead8Ok : q97xRead8.Valid 1 Sample.v :=
  (Grid.verified11776.1.slice (i:=81) (m:=1) (by decide +kernel))
private def q97xRead9 : Source := (Grid.aux1792.phi.slice 174 1)
private theorem q97xRead9Ok : q97xRead9.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel))
private def q97xRead10 : Source := (Grid.aux1792.dphi.slice 174 1)
private theorem q97xRead10Ok : q97xRead10.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel))
private def q97xRead11 : Source := (Grid.aux1792.dphi.slice 175 1)
private theorem q97xRead11Ok : q97xRead11.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel))
private def q97xRead12 : Source := (Grid.aux3328.phi.slice 124 1)
private theorem q97xRead12Ok : q97xRead12.Valid 1 Sample.phi :=
  (Grid.certified3328.phi.slice (i:=124) (m:=1) (by decide +kernel))
private def q97xRead13 : Source := (Grid.aux3328.dphi.slice 124 1)
private theorem q97xRead13Ok : q97xRead13.Valid 1 Sample.dphi :=
  (Grid.certified3328.dphi.slice (i:=124) (m:=1) (by decide +kernel))
private def q97xRead14 : Source := (Grid.aux3328.dphi.slice 125 1)
private theorem q97xRead14Ok : q97xRead14.Valid 1 Sample.dphi :=
  (Grid.certified3328.dphi.slice (i:=125) (m:=1) (by decide +kernel))
private def q97xRead15 : Source := (Grid.aux1792.sinc.slice 174 1)
private theorem q97xRead15Ok : q97xRead15.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=174) (m:=1) (by decide +kernel))
private def q97xRead16 : Source := (Grid.aux3328.sinc.slice 125 1)
private theorem q97xRead16Ok : q97xRead16.Valid 1 Sample.sinc :=
  (Grid.certified3328.sinc.slice (i:=125) (m:=1) (by decide +kernel))
private def q97xRead17 : Source := (Grid.aux1792.th.slice 174 1)
private theorem q97xRead17Ok : q97xRead17.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=174) (m:=1) (by decide +kernel))
private def q97xRead18 : Source := (Grid.aux3328.th.slice 125 1)
private theorem q97xRead18Ok : q97xRead18.Valid 1 Sample.th :=
  (Grid.certified3328.th.slice (i:=125) (m:=1) (by decide +kernel))
private def q97xRead19 : Source := (Grid.page12800.discount.slice 256 1)
private theorem q97xRead19Ok : q97xRead19.Valid 1 Sample.v :=
  (Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q97xRead20 : Source := (Grid.aux2560.phi.slice 99 1)
private theorem q97xRead20Ok : q97xRead20.Valid 1 Sample.phi :=
  (Grid.certified2560.phi.slice (i:=99) (m:=1) (by decide +kernel))
private def q97xRead21 : Source := (Grid.aux2560.dphi.slice 99 1)
private theorem q97xRead21Ok : q97xRead21.Valid 1 Sample.dphi :=
  (Grid.certified2560.dphi.slice (i:=99) (m:=1) (by decide +kernel))
private def q97xRead22 : Source := (Grid.aux2560.dphi.slice 100 1)
private theorem q97xRead22Ok : q97xRead22.Valid 1 Sample.dphi :=
  (Grid.certified2560.dphi.slice (i:=100) (m:=1) (by decide +kernel))
private def q97xRead23 : Source := (Grid.page12288.price.slice 0 1)
private theorem q97xRead23Ok : q97xRead23.Valid 1 Sample.U :=
  (Grid.verified12288.2.slice (i:=0) (m:=1) (by decide +kernel))
private def q97xRead24 : Source := (Grid.page13824.price.slice 1 1)
private theorem q97xRead24Ok : q97xRead24.Valid 1 Sample.U :=
  (Grid.verified13824.2.slice (i:=1) (m:=1) (by decide +kernel))
private def q97xRead25 : Source := (Grid.page12800.price.slice 256 1)
private theorem q97xRead25Ok : q97xRead25.Valid 1 Sample.U :=
  (Grid.verified12800.2.slice (i:=256) (m:=1) (by decide +kernel))
private def q97xRead26 : Source := (Grid.page12800.price.slice 257 1)
private theorem q97xRead26Ok : q97xRead26.Valid 1 Sample.U :=
  (Grid.verified12800.2.slice (i:=257) (m:=1) (by decide +kernel))
private def q97xRead27 : Source := (Grid.page2048.discount.slice 192 1)
private theorem q97xRead27Ok : q97xRead27.Valid 1 Sample.v :=
  (Grid.verified2048.1.slice (i:=192) (m:=1) (by decide +kernel))
private def q97xRead28 : Source := (Grid.page512.discount.slice 228 1)
private theorem q97xRead28Ok : q97xRead28.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=228) (m:=1) (by decide +kernel))
private def q97xRead29 : Source := (Grid.aux2560.psi.slice 99 1)
private theorem q97xRead29Ok : q97xRead29.Valid 1 Sample.psi :=
  (Grid.certified2560.psi.slice (i:=99) (m:=1) (by decide +kernel))
private def q97xRead30 : Source := (Grid.aux2560.psi.slice 100 1)
private theorem q97xRead30Ok : q97xRead30.Valid 1 Sample.psi :=
  (Grid.certified2560.psi.slice (i:=100) (m:=1) (by decide +kernel))
private def q97xRead31 : Source := (Grid.aux1792.psi.slice 174 1)
private theorem q97xRead31Ok : q97xRead31.Valid 1 Sample.psi :=
  (Grid.certified1792.psi.slice (i:=174) (m:=1) (by decide +kernel))
private def q97xRead32 : Source := (Grid.aux3328.psi.slice 125 1)
private theorem q97xRead32Ok : q97xRead32.Valid 1 Sample.psi :=
  (Grid.certified3328.psi.slice (i:=125) (m:=1) (by decide +kernel))
private def q97xRead33 : Source := (Grid.page1536.discount.slice 430 1)
private theorem q97xRead33Ok : q97xRead33.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=430) (m:=1) (by decide +kernel))
private def q97xRead34 : Source := (Grid.page3072.discount.slice 380 1)
private theorem q97xRead34Ok : q97xRead34.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=380) (m:=1) (by decide +kernel))
private def q97xRead35 : Source := (Grid.page3072.discount.slice 247 1)
private theorem q97xRead35Ok : q97xRead35.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=247) (m:=1) (by decide +kernel))
private def q97xRead36 : Source := (Grid.page5632.discount.slice 132 1)
private theorem q97xRead36Ok : q97xRead36.Valid 1 Sample.v :=
  (Grid.verified5632.1.slice (i:=132) (m:=1) (by decide +kernel))
def q97xInput : Cubes := ⟨⟨⟨0x0400030000000000,true⟩,⟨0x0400036000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400016796955555,true⟩⟩,⟨⟨0x040000650922eba0,true⟩,⟨0x04000080da76e64f,true⟩⟩⟩
def q97xLeaf : LeafData := ⟨⟨⟨q97xRead1,q97xRead2⟩,⟨⟨0x0400005310000000,true⟩,⟨q97xRead3,q97xRead4⟩⟩,⟨⟨0x04000040d0000000,true⟩,⟨q97xRead5,q97xRead6⟩⟩,⟨0x040001aaaaaaaaac,0x0400021555555558⟩,⟨q97xRead7,q97xRead8⟩,⟨⟨q97xRead9,⟨q97xRead10,q97xRead11⟩⟩,⟨q97xRead12,⟨q97xRead13,q97xRead14⟩⟩⟩,⟨q97xRead15,q97xRead16⟩,⟨q97xRead17,q97xRead18⟩,⟨⟨0x04000100c905cadf,0x04000103785ee6de⟩,⟨0x040000dd93e02132,0x04000124cf914d1b⟩,⟨0x040000b640beedf4,0x0400010000000000⟩,⟨0x040000b9d9e8fd17,true⟩,⟨0x040000d4846321bd,true⟩⟩⟩,⟨⟨q97xRead19,(some ⟨⟨q97xRead20,⟨q97xRead21,q97xRead22⟩⟩,⟨q97xRead10,q97xRead14⟩,⟨⟨q97xRead9,⟨q97xRead10,q97xRead11⟩⟩,⟨q97xRead12,⟨q97xRead13,q97xRead14⟩⟩⟩⟩)⟩,⟨⟨q97xRead23,q97xRead24⟩,⟨q97xRead25,q97xRead26⟩,q97xRead27,q97xRead28,⟨0x0400010911f8d9d2,0x0400010d69cdf501⟩,⟨0x040001d983e1f552,0x040001d983ed7030⟩,⟨0x040002092dff6a2c,0x040002092e0d5279⟩⟩,⟨⟨0x040000b640beedf4,0x0400010000000000,0x040000d4ebeb0141,0x040000d4ebeb0142⟩,⟨0x0400008aeb90a6c6,0x040000acf914c1bc,0x0400009b38c5e768,0x0400009b38c5e769⟩,⟨0x040000c51de63220,0x040000d464cad7e0,0x040000cd2f91ca22,0x040000cd2f91ca23⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000ef446f3a99,0x040000f787ad676b,0x040000f3e57ece08,0x040000f3e57ece09⟩⟩,⟨0x040001d983e1f552,0x040002092e0d5279,0x040001f1bcb10508,0x040001f1bcb10509⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,0x0400000000000000,0x0400000000000000⟩⟩,(some ⟨⟨⟨q97xRead29,q97xRead30⟩,⟨q97xRead10,q97xRead14⟩,⟨⟨q97xRead9,⟨q97xRead10,q97xRead11⟩⟩,⟨q97xRead12,⟨q97xRead13,q97xRead14⟩⟩⟩,⟨q97xRead31,q97xRead32⟩,⟨0x040000a31993af77,0x040000c774d8c07a⟩⟩,⟨0x04000194cd738221,0x040002029290833f,0x040001c5226c693d,0x040001c5226c693e⟩⟩)⟩
theorem q97xLeafValid : q97xLeaf.Valid 1 := ⟨⟨⟨q97xRead1Ok,q97xRead2Ok⟩,⟨q97xRead3Ok,q97xRead4Ok⟩,⟨q97xRead5Ok,q97xRead6Ok⟩,⟨q97xRead7Ok,q97xRead8Ok⟩,⟨⟨q97xRead9Ok,⟨q97xRead10Ok,q97xRead11Ok⟩⟩,⟨q97xRead12Ok,⟨q97xRead13Ok,q97xRead14Ok⟩⟩⟩,⟨q97xRead15Ok,q97xRead16Ok⟩,⟨q97xRead17Ok,q97xRead18Ok⟩⟩,⟨⟨q97xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q97xRead20Ok,⟨q97xRead21Ok,q97xRead22Ok⟩⟩,⟨q97xRead10Ok,q97xRead14Ok⟩,⟨⟨q97xRead9Ok,⟨q97xRead10Ok,q97xRead11Ok⟩⟩,⟨q97xRead12Ok,⟨q97xRead13Ok,q97xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q97xRead23Ok,q97xRead24Ok⟩,⟨q97xRead25Ok,q97xRead26Ok⟩,q97xRead27Ok,q97xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q97xRead29Ok,q97xRead30Ok⟩,⟨q97xRead10Ok,q97xRead14Ok⟩,⟨⟨q97xRead9Ok,⟨q97xRead10Ok,q97xRead11Ok⟩⟩,⟨q97xRead12Ok,⟨q97xRead13Ok,q97xRead14Ok⟩⟩⟩,⟨q97xRead31Ok,q97xRead32Ok⟩⟩)⟩
def q97xPay : BasicRead := ⟨⟨q97xRead33,q97xRead34⟩,⟨q97xRead35,q97xRead36⟩,(.left ⟨0x0400005d9ac4d188,0x0400008630af7eb6⟩ ⟨⟨0x040001110919374d,0x0400012df028e940⟩,⟨0x040000967d67aec1,0x040000c4e1550cb8⟩⟩ ⟨⟨0x0400011ae06af8ee,0x04000172829c5206⟩,⟨0x0400007513a1f587,0x040000c006813efa⟩⟩ ⟨⟨0x0400012745f30714,0x040001b6f3c9ec7a⟩,⟨0x0400005c6c07b3dd,0x040000ba04292a5b⟩⟩),⟨0x040001c18663b8b5,0x040001c18663b8b6⟩,⟨0x04001415e5b108a4,0x04001415e5b108a5⟩⟩
theorem q97xPayValid : q97xPay.Valid 1 := ⟨⟨q97xRead33Ok,q97xRead34Ok⟩,⟨q97xRead35Ok,q97xRead36Ok⟩⟩
theorem q97xCheck : Tiny.basic q97xLeaf 1 p13 .long q97xInput q97xPay = true := by decide +kernel
theorem q97xDone  : Solved p13 .long 78 1 q97xInput := Tiny.basic_sound q97xLeafValid q97xPayValid q97xCheck
end FreeOrder.FullInfo.Packed.GenLong13
