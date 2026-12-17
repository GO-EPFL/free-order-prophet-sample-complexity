import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q670xRead1 : Source := (Grid.page14336.discount.slice 256 1)
private theorem q670xRead1Ok : q670xRead1.Valid 1 Sample.v :=
  (Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q670xRead2 : Source := (Grid.page15360.discount.slice 0 1)
private theorem q670xRead2Ok : q670xRead2.Valid 1 Sample.v :=
  (Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q670xRead3 : Source := (Grid.page0.discount.slice 86 1)
private theorem q670xRead3Ok : q670xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=86) (m:=1) (by decide +kernel))
private def q670xRead4 : Source := (Grid.page0.discount.slice 87 1)
private theorem q670xRead4Ok : q670xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=87) (m:=1) (by decide +kernel))
private def q670xRead5 : Source := (Grid.page5632.discount.slice 278 1)
private theorem q670xRead5Ok : q670xRead5.Valid 1 Sample.v :=
  (Grid.verified5632.1.slice (i:=278) (m:=1) (by decide +kernel))
private def q670xRead6 : Source := (Grid.page5632.discount.slice 279 1)
private theorem q670xRead6Ok : q670xRead6.Valid 1 Sample.v :=
  (Grid.verified5632.1.slice (i:=279) (m:=1) (by decide +kernel))
private def q670xRead7 : Source := (Grid.page13312.discount.slice 229 1)
private theorem q670xRead7Ok : q670xRead7.Valid 1 Sample.v :=
  (Grid.verified13312.1.slice (i:=229) (m:=1) (by decide +kernel))
private def q670xRead8 : Source := (Grid.page14336.discount.slice 348 1)
private theorem q670xRead8Ok : q670xRead8.Valid 1 Sample.v :=
  (Grid.verified14336.1.slice (i:=348) (m:=1) (by decide +kernel))
private def q670xRead9 : Source := (Grid.aux512.phi.slice 163 1)
private theorem q670xRead9Ok : q670xRead9.Valid 1 Sample.phi :=
  (Grid.certified512.phi.slice (i:=163) (m:=1) (by decide +kernel))
private def q670xRead10 : Source := (Grid.aux512.dphi.slice 163 1)
private theorem q670xRead10Ok : q670xRead10.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=163) (m:=1) (by decide +kernel))
private def q670xRead11 : Source := (Grid.aux512.dphi.slice 164 1)
private theorem q670xRead11Ok : q670xRead11.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=164) (m:=1) (by decide +kernel))
private def q670xRead12 : Source := (Grid.aux1024.phi.slice 26 1)
private theorem q670xRead12Ok : q670xRead12.Valid 1 Sample.phi :=
  (Grid.certified1024.phi.slice (i:=26) (m:=1) (by decide +kernel))
private def q670xRead13 : Source := (Grid.aux1024.dphi.slice 26 1)
private theorem q670xRead13Ok : q670xRead13.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=26) (m:=1) (by decide +kernel))
private def q670xRead14 : Source := (Grid.aux1024.dphi.slice 27 1)
private theorem q670xRead14Ok : q670xRead14.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=27) (m:=1) (by decide +kernel))
private def q670xRead15 : Source := (Grid.aux512.sinc.slice 163 1)
private theorem q670xRead15Ok : q670xRead15.Valid 1 Sample.sinc :=
  (Grid.certified512.sinc.slice (i:=163) (m:=1) (by decide +kernel))
private def q670xRead16 : Source := (Grid.aux1024.sinc.slice 27 1)
private theorem q670xRead16Ok : q670xRead16.Valid 1 Sample.sinc :=
  (Grid.certified1024.sinc.slice (i:=27) (m:=1) (by decide +kernel))
private def q670xRead17 : Source := (Grid.aux512.th.slice 163 1)
private theorem q670xRead17Ok : q670xRead17.Valid 1 Sample.th :=
  (Grid.certified512.th.slice (i:=163) (m:=1) (by decide +kernel))
private def q670xRead18 : Source := (Grid.aux1024.th.slice 27 1)
private theorem q670xRead18Ok : q670xRead18.Valid 1 Sample.th :=
  (Grid.certified1024.th.slice (i:=27) (m:=1) (by decide +kernel))
private def q670xRead19 : Source := (Grid.page14848.discount.slice 128 1)
private theorem q670xRead19Ok : q670xRead19.Valid 1 Sample.v :=
  (Grid.verified14848.1.slice (i:=128) (m:=1) (by decide +kernel))
private def q670xRead20 : Source := (Grid.page14336.price.slice 256 1)
private theorem q670xRead20Ok : q670xRead20.Valid 1 Sample.U :=
  (Grid.verified14336.2.slice (i:=256) (m:=1) (by decide +kernel))
private def q670xRead21 : Source := (Grid.page15360.price.slice 1 1)
private theorem q670xRead21Ok : q670xRead21.Valid 1 Sample.U :=
  (Grid.verified15360.2.slice (i:=1) (m:=1) (by decide +kernel))
private def q670xRead22 : Source := (Grid.page14848.price.slice 128 1)
private theorem q670xRead22Ok : q670xRead22.Valid 1 Sample.U :=
  (Grid.verified14848.2.slice (i:=128) (m:=1) (by decide +kernel))
private def q670xRead23 : Source := (Grid.page14848.price.slice 129 1)
private theorem q670xRead23Ok : q670xRead23.Valid 1 Sample.U :=
  (Grid.verified14848.2.slice (i:=129) (m:=1) (by decide +kernel))
private def q670xRead24 : Source := (Grid.page0.discount.slice 464 1)
private theorem q670xRead24Ok : q670xRead24.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=464) (m:=1) (by decide +kernel))
private def q670xRead25 : Source := (Grid.page0.discount.slice 167 1)
private theorem q670xRead25Ok : q670xRead25.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=167) (m:=1) (by decide +kernel))
private def q670xRead26 : Source := (Grid.page512.discount.slice 163 1)
private theorem q670xRead26Ok : q670xRead26.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=163) (m:=1) (by decide +kernel))
private def q670xRead27 : Source := (Grid.page1024.discount.slice 26 1)
private theorem q670xRead27Ok : q670xRead27.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=26) (m:=1) (by decide +kernel))
private def q670xRead28 : Source := (Grid.page512.discount.slice 503 1)
private theorem q670xRead28Ok : q670xRead28.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=503) (m:=1) (by decide +kernel))
private def q670xRead29 : Source := (Grid.page1536.discount.slice 16 1)
private theorem q670xRead29Ok : q670xRead29.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=16) (m:=1) (by decide +kernel))
def q670xInput : Cubes := ⟨⟨⟨0x0400039000000000,true⟩,⟨0x040003c000000000,true⟩⟩,⟨⟨0x0400000ac083126e,true⟩,⟨0x0400000e147ae148,true⟩⟩,⟨⟨0x040003edf0000000,true⟩,⟨0x040004a96c000000,true⟩⟩,⟨⟨0x040000f000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q670xLeaf : LeafData := ⟨⟨⟨q670xRead1,q670xRead2⟩,⟨⟨0x0400000560000000,true⟩,⟨q670xRead3,q670xRead4⟩⟩,⟨⟨0x0400017160000000,true⟩,⟨q670xRead5,q670xRead6⟩⟩,⟨0x0400122e8ba2e850,0x040017cf3cf3d08d⟩,⟨q670xRead7,q670xRead8⟩,⟨⟨q670xRead9,⟨q670xRead10,q670xRead11⟩⟩,⟨q670xRead12,⟨q670xRead13,q670xRead14⟩⟩⟩,⟨q670xRead15,q670xRead16⟩,⟨q670xRead17,q670xRead18⟩,⟨⟨0x040001003275fa31,0x040001005830beab⟩,⟨0x040008dc4cf072ab,0x04000bb42d7f11e1⟩,⟨0x04000036ea1394a6,0x04000041263072c7⟩,⟨0x040000fabc205bec,true⟩,⟨0x0400018666c01670,true⟩⟩⟩,⟨⟨q670xRead19,none⟩,⟨⟨q670xRead20,q670xRead21⟩,⟨q670xRead22,q670xRead23⟩,q670xRead24,q670xRead25,⟨0x040001062a60fdd8,0x0400010779645ebb⟩,⟨0x0400021f9eb1f188,0x0400021f9ec11306⟩,⟨0x04000234dfc03fdb,0x04000234dfd09627⟩⟩,⟨⟨0x04000036ea1394a6,0x04000041263072c7,0x0400003b987505ee,0x0400003b987505ef⟩,⟨0x040000cbc1c38c5f,0x040000dbbc4f1a4a,0x040000d3dc7dc373,0x040000d3dc7dc374⟩,⟨0x040000dac3c57364,0x040000e057f9f643,0x040000dda658b3d2,0x040000dda658b3d3⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000e219746880,0x040000ea58097710,0x040000e66ed252e4,0x040000e66ed252e5⟩⟩,⟨0x0400021f9eb1f188,0x04000234dfd09627,0x0400022a67b7f83f,0x0400022a67b7f840⟩,⟨0x0400078fcc40da69,0x04000ad236aad274,0x040009034b3dc787,0x040009034b3dc788⟩,⟨⟨0x0400122e8ba2e850,0x040017cf3cf3d08d,0x0400149e59bb61e0,0x0400149e59bb61e1⟩,⟨0x0400078fcc40da69,0x04000ad236aad274,0x040009034b3dc787,0x040009034b3dc788⟩,0x0400078fcc40da69,0x04000ad236aad274⟩⟩,none⟩
theorem q670xLeafValid : q670xLeaf.Valid 1 := ⟨⟨⟨q670xRead1Ok,q670xRead2Ok⟩,⟨q670xRead3Ok,q670xRead4Ok⟩,⟨q670xRead5Ok,q670xRead6Ok⟩,⟨q670xRead7Ok,q670xRead8Ok⟩,⟨⟨q670xRead9Ok,⟨q670xRead10Ok,q670xRead11Ok⟩⟩,⟨q670xRead12Ok,⟨q670xRead13Ok,q670xRead14Ok⟩⟩⟩,⟨q670xRead15Ok,q670xRead16Ok⟩,⟨q670xRead17Ok,q670xRead18Ok⟩⟩,⟨⟨q670xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q670xRead20Ok,q670xRead21Ok⟩,⟨q670xRead22Ok,q670xRead23Ok⟩,q670xRead24Ok,q670xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q670xPay : BasicRead := ⟨⟨q670xRead26,q670xRead27⟩,⟨q670xRead28,q670xRead29⟩,(.right ⟨0x0400076bdad880fb,0x04000951d72a0d3a⟩ ⟨⟨0x0400021f9eb1f188,0x04000234dfd09627⟩,⟨0x040000103bdef63b,0x0400001de72c6e08⟩⟩),⟨0x0400000000000000,0x0400000000000000⟩,⟨0x0400000000000000,0x0400000000000000⟩⟩
theorem q670xPayValid : q670xPay.Valid 1 := ⟨⟨q670xRead26Ok,q670xRead27Ok⟩,⟨q670xRead28Ok,q670xRead29Ok⟩⟩
theorem q670xCheck : Mixed.ExactPayment.basic q670xLeaf 1 pMidFive .long q670xInput q670xPay = true := by decide +kernel
theorem q670xDone  : Solved pMidFive .long 1 1 q670xInput := Mixed.ExactPayment.basic_sound q670xLeafValid q670xPayValid q670xCheck
end FreeOrder.FullInfo.Packed.GenFiveLong
