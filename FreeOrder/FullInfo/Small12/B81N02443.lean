import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q160xRead1 : Source := (Grid.page9216.discount.slice 0 1)
private theorem q160xRead1Ok : q160xRead1.Valid 1 Sample.v :=
  (Grid.verified9216.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q160xRead2 : Source := (Grid.page10752.discount.slice 0 1)
private theorem q160xRead2Ok : q160xRead2.Valid 1 Sample.v :=
  (Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q160xRead3 : Source := (Grid.page512.discount.slice 186 1)
private theorem q160xRead3Ok : q160xRead3.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=186) (m:=1) (by decide +kernel))
private def q160xRead4 : Source := (Grid.page512.discount.slice 187 1)
private theorem q160xRead4Ok : q160xRead4.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=187) (m:=1) (by decide +kernel))
private def q160xRead5 : Source := (Grid.page1024.discount.slice 432 1)
private theorem q160xRead5Ok : q160xRead5.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=432) (m:=1) (by decide +kernel))
private def q160xRead6 : Source := (Grid.page1024.discount.slice 433 1)
private theorem q160xRead6Ok : q160xRead6.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=433) (m:=1) (by decide +kernel))
private def q160xRead7 : Source := (Grid.page8192.discount.slice 8 1)
private theorem q160xRead7Ok : q160xRead7.Valid 1 Sample.v :=
  (Grid.verified8192.1.slice (i:=8) (m:=1) (by decide +kernel))
private def q160xRead8 : Source := (Grid.page9728.discount.slice 326 1)
private theorem q160xRead8Ok : q160xRead8.Valid 1 Sample.v :=
  (Grid.verified9728.1.slice (i:=326) (m:=1) (by decide +kernel))
private def q160xRead9 : Source := (Grid.aux512.phi.slice 186 1)
private theorem q160xRead9Ok : q160xRead9.Valid 1 Sample.phi :=
  (Grid.certified512.phi.slice (i:=186) (m:=1) (by decide +kernel))
private def q160xRead10 : Source := (Grid.aux512.dphi.slice 186 1)
private theorem q160xRead10Ok : q160xRead10.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=186) (m:=1) (by decide +kernel))
private def q160xRead11 : Source := (Grid.aux512.dphi.slice 187 1)
private theorem q160xRead11Ok : q160xRead11.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=187) (m:=1) (by decide +kernel))
private def q160xRead12 : Source := (Grid.aux768.phi.slice 247 1)
private theorem q160xRead12Ok : q160xRead12.Valid 1 Sample.phi :=
  (Grid.certified768.phi.slice (i:=247) (m:=1) (by decide +kernel))
private def q160xRead13 : Source := (Grid.aux768.dphi.slice 247 1)
private theorem q160xRead13Ok : q160xRead13.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=247) (m:=1) (by decide +kernel))
private def q160xRead14 : Source := (Grid.aux768.dphi.slice 248 1)
private theorem q160xRead14Ok : q160xRead14.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=248) (m:=1) (by decide +kernel))
private def q160xRead15 : Source := (Grid.aux512.sinc.slice 186 1)
private theorem q160xRead15Ok : q160xRead15.Valid 1 Sample.sinc :=
  (Grid.certified512.sinc.slice (i:=186) (m:=1) (by decide +kernel))
private def q160xRead16 : Source := (Grid.aux768.sinc.slice 248 1)
private theorem q160xRead16Ok : q160xRead16.Valid 1 Sample.sinc :=
  (Grid.certified768.sinc.slice (i:=248) (m:=1) (by decide +kernel))
private def q160xRead17 : Source := (Grid.aux512.th.slice 186 1)
private theorem q160xRead17Ok : q160xRead17.Valid 1 Sample.th :=
  (Grid.certified512.th.slice (i:=186) (m:=1) (by decide +kernel))
private def q160xRead18 : Source := (Grid.aux768.th.slice 248 1)
private theorem q160xRead18Ok : q160xRead18.Valid 1 Sample.th :=
  (Grid.certified768.th.slice (i:=248) (m:=1) (by decide +kernel))
private def q160xRead19 : Source := (Grid.page9728.discount.slice 256 1)
private theorem q160xRead19Ok : q160xRead19.Valid 1 Sample.v :=
  (Grid.verified9728.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q160xRead20 : Source := (Grid.aux768.phi.slice 88 1)
private theorem q160xRead20Ok : q160xRead20.Valid 1 Sample.phi :=
  (Grid.certified768.phi.slice (i:=88) (m:=1) (by decide +kernel))
private def q160xRead21 : Source := (Grid.aux768.dphi.slice 88 1)
private theorem q160xRead21Ok : q160xRead21.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=88) (m:=1) (by decide +kernel))
private def q160xRead22 : Source := (Grid.aux768.dphi.slice 89 1)
private theorem q160xRead22Ok : q160xRead22.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=89) (m:=1) (by decide +kernel))
private def q160xRead23 : Source := (Grid.page9216.price.slice 0 1)
private theorem q160xRead23Ok : q160xRead23.Valid 1 Sample.U :=
  (Grid.verified9216.2.slice (i:=0) (m:=1) (by decide +kernel))
private def q160xRead24 : Source := (Grid.page10752.price.slice 1 1)
private theorem q160xRead24Ok : q160xRead24.Valid 1 Sample.U :=
  (Grid.verified10752.2.slice (i:=1) (m:=1) (by decide +kernel))
private def q160xRead25 : Source := (Grid.page9728.price.slice 256 1)
private theorem q160xRead25Ok : q160xRead25.Valid 1 Sample.U :=
  (Grid.verified9728.2.slice (i:=256) (m:=1) (by decide +kernel))
private def q160xRead26 : Source := (Grid.page9728.price.slice 257 1)
private theorem q160xRead26Ok : q160xRead26.Valid 1 Sample.U :=
  (Grid.verified9728.2.slice (i:=257) (m:=1) (by decide +kernel))
private def q160xRead27 : Source := (Grid.page512.discount.slice 405 1)
private theorem q160xRead27Ok : q160xRead27.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=405) (m:=1) (by decide +kernel))
private def q160xRead28 : Source := (Grid.page0.discount.slice 288 1)
private theorem q160xRead28Ok : q160xRead28.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=288) (m:=1) (by decide +kernel))
private def q160xRead29 : Source := (Grid.aux768.psi.slice 88 1)
private theorem q160xRead29Ok : q160xRead29.Valid 1 Sample.psi :=
  (Grid.certified768.psi.slice (i:=88) (m:=1) (by decide +kernel))
private def q160xRead30 : Source := (Grid.aux768.psi.slice 89 1)
private theorem q160xRead30Ok : q160xRead30.Valid 1 Sample.psi :=
  (Grid.certified768.psi.slice (i:=89) (m:=1) (by decide +kernel))
private def q160xRead31 : Source := (Grid.aux512.psi.slice 186 1)
private theorem q160xRead31Ok : q160xRead31.Valid 1 Sample.psi :=
  (Grid.certified512.psi.slice (i:=186) (m:=1) (by decide +kernel))
private def q160xRead32 : Source := (Grid.aux768.psi.slice 248 1)
private theorem q160xRead32Ok : q160xRead32.Valid 1 Sample.psi :=
  (Grid.certified768.psi.slice (i:=248) (m:=1) (by decide +kernel))
private def q160xRead33 : Source := (Grid.page512.discount.slice 503 1)
private theorem q160xRead33Ok : q160xRead33.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=503) (m:=1) (by decide +kernel))
private def q160xRead34 : Source := (Grid.page1024.discount.slice 129 1)
private theorem q160xRead34Ok : q160xRead34.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=129) (m:=1) (by decide +kernel))
private def q160xRead35 : Source := (Grid.page1536.discount.slice 428 1)
private theorem q160xRead35Ok : q160xRead35.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=428) (m:=1) (by decide +kernel))
def q160xInput : Cubes := ⟨⟨⟨0x0400024000000000,true⟩,⟨0x040002a000000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400005ae2aaaaaa,true⟩,⟨0x0400008429ffffff,true⟩⟩,⟨⟨0x040000689caf55aa,true⟩,⟨0x040000a0b8b2f87a,true⟩⟩⟩
def q160xLeaf : LeafData := ⟨⟨⟨q160xRead1,q160xRead2⟩,⟨⟨0x0400002ba0000000,true⟩,⟨q160xRead3,q160xRead4⟩⟩,⟨⟨0x0400005b00000000,true⟩,⟨q160xRead5,q160xRead6⟩⟩,⟨0x0400021555555553,0x040003555555555f⟩,⟨q160xRead7,q160xRead8⟩,⟨⟨q160xRead9,⟨q160xRead10,q160xRead11⟩⟩,⟨q160xRead12,⟨q160xRead13,q160xRead14⟩⟩⟩,⟨q160xRead15,q160xRead16⟩,⟨q160xRead17,q160xRead18⟩,⟨⟨0x04000101e727853a,0x04000104c147a325⟩,⟨0x040000fec3004f59,0x040001aa109a1991⟩,⟨0x040001efde5848c5,0x040002d11572c0ad⟩,⟨0x040000d82a3bb882,true⟩,⟨0x04000081e889c99a,true⟩⟩⟩,⟨⟨q160xRead19,(some ⟨⟨q160xRead20,⟨q160xRead21,q160xRead22⟩⟩,⟨q160xRead10,q160xRead14⟩,⟨⟨q160xRead9,⟨q160xRead10,q160xRead11⟩⟩,⟨q160xRead12,⟨q160xRead13,q160xRead14⟩⟩⟩⟩)⟩,⟨⟨q160xRead23,q160xRead24⟩,⟨q160xRead25,q160xRead26⟩,q160xRead27,q160xRead28,⟨0x04000113fe2bbff3,0x0400011e29422c49⟩,⟨0x040001763fbd7eb2,0x040001763fc4aa88⟩,⟨0x040001a7c85d49a4,0x040001a7c8667b99⟩⟩,⟨⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000cd28eab10e,0x040000daba0bbf7f,0x040000d3b9e69e63,0x040000d3b9e69e64⟩,⟨0x0400009cd322ff83,0x040000b271316fd4,0x040000a7f2e3d8ef,0x040000a7f2e3d8f0⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000f2c9f40aea,0x040000f994d3af02,0x040000f69cc7e57d,0x040000f69cc7e57e⟩⟩,⟨0x040001763fbd7eb2,0x040001a7c8667b99,0x0400018ed826fd78,0x0400018ed826fd79⟩,⟨0x04001260ab653e3a,0x040026e24134e63f,0x04001a45248be406,0x04001a45248be407⟩,⟨⟨0x0400021555555553,0x040003555555555f,0x040002906906906d,0x040002906906906e⟩,⟨0x0400010000000000,0x0400010000000000,0x0400010000000000,0x0400010000000000⟩,0x04001260ab653e3a,0x040026e24134e63f⟩⟩,(some ⟨⟨⟨q160xRead29,q160xRead30⟩,⟨q160xRead10,q160xRead14⟩,⟨⟨q160xRead9,⟨q160xRead10,q160xRead11⟩⟩,⟨q160xRead12,⟨q160xRead13,q160xRead14⟩⟩⟩,⟨q160xRead31,q160xRead32⟩,⟨0x040000e196dea745,0x040000eace84f3c7⟩⟩,⟨0x0400015ff5c7e726,0x040001a878b4bc5a,0x04000180d47120c5,0x04000180d47120c6⟩⟩)⟩
theorem q160xLeafValid : q160xLeaf.Valid 1 := ⟨⟨⟨q160xRead1Ok,q160xRead2Ok⟩,⟨q160xRead3Ok,q160xRead4Ok⟩,⟨q160xRead5Ok,q160xRead6Ok⟩,⟨q160xRead7Ok,q160xRead8Ok⟩,⟨⟨q160xRead9Ok,⟨q160xRead10Ok,q160xRead11Ok⟩⟩,⟨q160xRead12Ok,⟨q160xRead13Ok,q160xRead14Ok⟩⟩⟩,⟨q160xRead15Ok,q160xRead16Ok⟩,⟨q160xRead17Ok,q160xRead18Ok⟩⟩,⟨⟨q160xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q160xRead20Ok,⟨q160xRead21Ok,q160xRead22Ok⟩⟩,⟨q160xRead10Ok,q160xRead14Ok⟩,⟨⟨q160xRead9Ok,⟨q160xRead10Ok,q160xRead11Ok⟩⟩,⟨q160xRead12Ok,⟨q160xRead13Ok,q160xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q160xRead23Ok,q160xRead24Ok⟩,⟨q160xRead25Ok,q160xRead26Ok⟩,q160xRead27Ok,q160xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q160xRead29Ok,q160xRead30Ok⟩,⟨q160xRead10Ok,q160xRead14Ok⟩,⟨⟨q160xRead9Ok,⟨q160xRead10Ok,q160xRead11Ok⟩⟩,⟨q160xRead12Ok,⟨q160xRead13Ok,q160xRead14Ok⟩⟩⟩,⟨q160xRead31Ok,q160xRead32Ok⟩⟩)⟩
def q160xPay : BasicRead := ⟨⟨q160xRead3,q160xRead33⟩,⟨q160xRead34,q160xRead35⟩,(.left ⟨0x0400007218513913,0x04000093d24d6c13⟩ ⟨⟨0x040000f1430ca313,0x040000fb0e93e877⟩,⟨0x040000c655db7fd7,0x040000da9d057aa7⟩⟩ ⟨⟨0x040000faac62ee03,0x04000114eca6cfb6⟩,⟨0x040000b7a4b56eba,0x040000d64e08faf1⟩⟩ ⟨⟨0x040001102f34f961,0x04000140606b1ab6⟩,⟨0x040000a0fb599346,0x040000cc83627d75⟩⟩),⟨0x0400048e57318fbc,0x0400048e57318fbd⟩,⟨0x0400097cdc3c52b3,0x0400097cdc3c52b4⟩⟩
theorem q160xPayValid : q160xPay.Valid 1 := ⟨⟨q160xRead3Ok,q160xRead33Ok⟩,⟨q160xRead34Ok,q160xRead35Ok⟩⟩
theorem q160xCheck : q160xLeaf.basic 1 p12 .small q160xInput q160xPay = true := by decide +kernel
theorem q160xDone  : Solved p12 .small 81 1 q160xInput := q160xLeafValid.basic q160xPayValid q160xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
