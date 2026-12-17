import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q98xRead1 : Source := ⟨0x02a0000000000000000000000000000002700,0x040000128b696ecc0000000000000000040000165e78c6af,0x040000128b697f150000000000000000040000165e78d8fe⟩
private theorem q98xRead1Ok : q98xRead1.Valid 2 Sample.v :=
  ((Grid.verified9728.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead2 : Source := ⟨0x02d0000000000000000000000000000002a00,0x0400000f5fbe1e870000000000000000040000128b696ecc,0x0400000f5fbe2cf00000000000000000040000128b697f15⟩
private theorem q98xRead2Ok : q98xRead2.Valid 2 Sample.v :=
  ((Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead3 : Source := ⟨0x072d00000000000000000000000000000526,0x040000a37ae626fc0000000000000000040000b990657f62,0x040000a37ae641820000000000000000040000b990659525⟩
private theorem q98xRead3Ok : q98xRead3.Valid 2 Sample.v :=
  ((Grid.verified1024.1.slice (i:=294) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=301) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead4 : Source := ⟨0x05260000000000000000000000000000072d,0x040000b990657f620000000000000000040000a37ae626fc,0x040000b9906595250000000000000000040000a37ae64182⟩
private theorem q98xRead4Ok : q98xRead4.Valid 2 Sample.v :=
  q98xRead3Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead5 : Source := ⟨0x072e00000000000000000000000000000527,0x040000a370aeca550000000000000000040000b984ccd5cf,0x040000a370aee4dd0000000000000000040000b984cceb95⟩
private theorem q98xRead5Ok : q98xRead5.Valid 2 Sample.v :=
  ((Grid.verified1024.1.slice (i:=295) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=302) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead6 : Source := ⟨0x05270000000000000000000000000000072e,0x040000b984ccd5cf0000000000000000040000a370aeca55,0x040000b984cceb950000000000000000040000a370aee4dd⟩
private theorem q98xRead6Ok : q98xRead6.Valid 2 Sample.v :=
  q98xRead5Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead7 : Source := ⟨0x04040000000000000000000000000000028b,0x040000c72dab4b170000000000000000040000da61928f04,0x040000c72dab5d660000000000000000040000da61929bcd⟩
private theorem q98xRead7Ok : q98xRead7.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=139) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=4) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead8 : Source := ⟨0x04050000000000000000000000000000028c,0x040000c72138d3f60000000000000000040000da53ece308,0x040000c72138e6490000000000000000040000da53ecefd5⟩
private theorem q98xRead8Ok : q98xRead8.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=140) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=5) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead9 : Source := ⟨0x0206600000000000000000000000000001b7a,0x04000021cb31761500000000000000000400002df72e82fb,0x04000021cb318d4900000000000000000400002df72e9dfe⟩
private theorem q98xRead9Ok : q98xRead9.Valid 2 Sample.v :=
  ((Grid.verified6656.1.slice (i:=378) (m:=1) (by decide +kernel)).append (Grid.verified8192.1.slice (i:=102) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead10 : Source := ⟨0x02771000000000000000000000000000022d3,0x04000015c2a6586900000000000000000400001d0a299727,0x04000015c2a66a6a00000000000000000400001d0a29ac81⟩
private theorem q98xRead10Ok : q98xRead10.Valid 2 Sample.v :=
  ((Grid.verified8704.1.slice (i:=211) (m:=1) (by decide +kernel)).append (Grid.verified9728.1.slice (i:=369) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead11 : Source := ⟨0x072d0000000000000000000000000000058e,0x040000957d1b9370000000000000000004000090315a856f,0x040000957d1cd6c5000000000000000004000090315c00f8⟩
private theorem q98xRead11Ok : q98xRead11.Valid 2 Sample.phi :=
  ((Grid.certified1280.phi.slice (i:=142) (m:=1) (by decide +kernel)).append (Grid.certified1792.phi.slice (i:=45) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead12 : Source := ⟨0x058e0000000000000000000000000000072d,0x04000090315a856f0000000000000000040000957d1b9370,0x04000090315c00f80000000000000000040000957d1cd6c5⟩
private theorem q98xRead12Ok : q98xRead12.Valid 2 Sample.phi :=
  q98xRead11Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead13 : Source := ⟨0x072d0000000000000000000000000000058e,0x04000035a934696c000000000000000004000032e85b9f36,0x04000035a938c7fb000000000000000004000032e862ae25⟩
private theorem q98xRead13Ok : q98xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified1280.dphi.slice (i:=142) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.slice (i:=45) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead14 : Source := ⟨0x058e0000000000000000000000000000072d,0x04000032e85b9f36000000000000000004000035a934696c,0x04000032e862ae25000000000000000004000035a938c7fb⟩
private theorem q98xRead14Ok : q98xRead14.Valid 2 Sample.dphi :=
  q98xRead13Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead15 : Source := ⟨0x072e0000000000000000000000000000058f,0x04000035aaf4f5c7000000000000000004000032ea010b63,0x04000035aaf95330000000000000000004000032ea0817f4⟩
private theorem q98xRead15Ok : q98xRead15.Valid 2 Sample.dphi :=
  ((Grid.certified1280.dphi.slice (i:=143) (m:=1) (by decide +kernel)).append (Grid.certified1792.dphi.slice (i:=46) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead16 : Source := ⟨0x058f0000000000000000000000000000072e,0x04000032ea010b63000000000000000004000035aaf4f5c7,0x04000032ea0817f4000000000000000004000035aaf95330⟩
private theorem q98xRead16Ok : q98xRead16.Valid 2 Sample.dphi :=
  q98xRead15Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead17 : Source := ⟨0x0b8500000000000000000000000000000999,0x040000a5267f196f00000000000000000400009df14fba57,0x040000a526801dd400000000000000000400009df150d123⟩
private theorem q98xRead17Ok : q98xRead17.Valid 2 Sample.phi :=
  ((Grid.certified2304.phi.slice (i:=153) (m:=1) (by decide +kernel)).append (Grid.certified2816.phi.slice (i:=133) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead18 : Source := ⟨0x099900000000000000000000000000000b85,0x0400009df14fba570000000000000000040000a5267f196f,0x0400009df150d1230000000000000000040000a526801dd4⟩
private theorem q98xRead18Ok : q98xRead18.Valid 2 Sample.phi :=
  q98xRead17Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead19 : Source := ⟨0x0b8500000000000000000000000000000999,0x0400003df35e5f0f00000000000000000400003a1c0618ac,0x0400003df3602e0600000000000000000400003a1c08a36f⟩
private theorem q98xRead19Ok : q98xRead19.Valid 2 Sample.dphi :=
  ((Grid.certified2304.dphi.slice (i:=153) (m:=1) (by decide +kernel)).append (Grid.certified2816.dphi.slice (i:=133) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead20 : Source := ⟨0x099900000000000000000000000000000b85,0x0400003a1c0618ac00000000000000000400003df35e5f0f,0x0400003a1c08a36f00000000000000000400003df3602e06⟩
private theorem q98xRead20Ok : q98xRead20.Valid 2 Sample.dphi :=
  q98xRead19Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead21 : Source := ⟨0x0b860000000000000000000000000000099a,0x0400003df571918a00000000000000000400003a1df2d31e,0x0400003df573603700000000000000000400003a1df55d66⟩
private theorem q98xRead21Ok : q98xRead21.Valid 2 Sample.dphi :=
  ((Grid.certified2304.dphi.slice (i:=154) (m:=1) (by decide +kernel)).append (Grid.certified2816.dphi.slice (i:=134) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead22 : Source := ⟨0x099a00000000000000000000000000000b86,0x0400003a1df2d31e00000000000000000400003df571918a,0x0400003a1df55d6600000000000000000400003df5736037⟩
private theorem q98xRead22Ok : q98xRead22.Valid 2 Sample.dphi :=
  q98xRead21Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead23 : Source := ⟨0x072d0000000000000000000000000000058e,0x040000ce4b32da370000000000000000040000d849b2b750,0x040000ce4b33155c0000000000000000040000d849b2f921⟩
private theorem q98xRead23Ok : q98xRead23.Valid 2 Sample.sinc :=
  ((Grid.certified1280.sinc.slice (i:=142) (m:=1) (by decide +kernel)).append (Grid.certified1792.sinc.slice (i:=45) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead24 : Source := ⟨0x058e0000000000000000000000000000072d,0x040000d849b2b7500000000000000000040000ce4b32da37,0x040000d849b2f9210000000000000000040000ce4b33155c⟩
private theorem q98xRead24Ok : q98xRead24.Valid 2 Sample.sinc :=
  q98xRead23Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead25 : Source := ⟨0x0b860000000000000000000000000000099a,0x040000b6788757a60000000000000000040000c07fa227c0,0x040000b6788784110000000000000000040000c07fa25a22⟩
private theorem q98xRead25Ok : q98xRead25.Valid 2 Sample.sinc :=
  ((Grid.certified2304.sinc.slice (i:=154) (m:=1) (by decide +kernel)).append (Grid.certified2816.sinc.slice (i:=134) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead26 : Source := ⟨0x099a00000000000000000000000000000b86,0x040000c07fa227c00000000000000000040000b6788757a6,0x040000c07fa25a220000000000000000040000b678878411⟩
private theorem q98xRead26Ok : q98xRead26.Valid 2 Sample.sinc :=
  q98xRead25Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead27 : Source := ⟨0x072d0000000000000000000000000000058e,0x0400007de594981500000000000000000400007ebacd9c8c,0x0400007de594c42500000000000000000400007ebacdc9be⟩
private theorem q98xRead27Ok : q98xRead27.Valid 2 Sample.th :=
  ((Grid.certified1280.th.slice (i:=142) (m:=1) (by decide +kernel)).append (Grid.certified1792.th.slice (i:=45) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead28 : Source := ⟨0x058e0000000000000000000000000000072d,0x0400007ebacd9c8c00000000000000000400007de5949815,0x0400007ebacdc9be00000000000000000400007de594c425⟩
private theorem q98xRead28Ok : q98xRead28.Valid 2 Sample.th :=
  q98xRead27Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q98xRead29 : Source := ⟨0x0b860000000000000000000000000000099a,0x0400007abd62652000000000000000000400007c4ace9683,0x0400007abd628d5300000000000000000400007c4acec086⟩
private theorem q98xRead29Ok : q98xRead29.Valid 2 Sample.th :=
  ((Grid.certified2304.th.slice (i:=154) (m:=1) (by decide +kernel)).append (Grid.certified2816.th.slice (i:=134) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q98xRead30 : Source := ⟨0x099a00000000000000000000000000000b86,0x0400007c4ace968300000000000000000400007abd626520,0x0400007c4acec08600000000000000000400007abd628d53⟩
private theorem q98xRead30Ok : q98xRead30.Valid 2 Sample.th :=
  q98xRead29Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
def q98xInput : Cubes := ⟨⟨⟨0x040002a00000000000000000000000000400027000000000,true⟩,⟨0x040002d0000000000000000000000000040002a000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400009999999999,true⟩,⟨0x04000099999999990000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000b93471c71c0000000000000000040000b834e38e38,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x0400008fa557c828000000000000000004000088ac095602,true⟩,⟨0x040000cb8ada964a0000000000000000040000bc255a0e45,true⟩⟩⟩
def q98xContract : ContractData := ⟨⟨q98xRead1,q98xRead2⟩,⟨⟨0x0400005260000000000000000000000004000072d0000000,true⟩,⟨q98xRead4,q98xRead6⟩⟩,⟨⟨0x0400004040000000000000000000000004000028b0000000,true⟩,⟨q98xRead7,q98xRead8⟩⟩,⟨0x040001aaaaaaaaac0000000000000000040001638e38e38d,0x04000215555555580000000000000000040001aaaaaaaaad⟩,⟨q98xRead9,q98xRead10⟩,⟨⟨q98xRead12,⟨q98xRead14,q98xRead16⟩⟩,⟨q98xRead18,⟨q98xRead20,q98xRead22⟩⟩⟩,⟨q98xRead24,q98xRead26⟩,⟨q98xRead28,q98xRead30⟩,⟨⟨0x04000101dccfdfcc000000000000000004000103564c038b,0x040001048a09cca1000000000000000004000108863f9a1e⟩,⟨0x040000da3060e2d50000000000000000040000b77b600f18,0x0400011c8d56ef7c0000000000000000040000e93ebacb54⟩,⟨0x040001000000000000000000000000000400010000000000,0x04000161db576c38000000000000000004000163c64210e2⟩,⟨0x040000ba3bd1cee90000000000000000040000a4950ad314,true⟩,⟨0x040000b41e6da2090000000000000000040000b386a7495c,true⟩⟩⟩
theorem q98xContractValid : q98xContract.Valid 2 := ⟨⟨q98xRead1Ok,q98xRead2Ok⟩,⟨q98xRead4Ok,q98xRead6Ok⟩,⟨q98xRead7Ok,q98xRead8Ok⟩,⟨q98xRead9Ok,q98xRead10Ok⟩,⟨⟨q98xRead12Ok,⟨q98xRead14Ok,q98xRead16Ok⟩⟩,⟨q98xRead18Ok,⟨q98xRead20Ok,q98xRead22Ok⟩⟩⟩,⟨q98xRead24Ok,q98xRead26Ok⟩,⟨q98xRead28Ok,q98xRead30Ok⟩⟩
def q98xLeft : Cubes := ⟨⟨⟨0x040002a00000000000000000000000000400027000000000,true⟩,⟨0x040002d0000000000000000000000000040002a000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400009999999999,true⟩,⟨0x04000099999999990000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000b93471c71c0000000000000000040000b834e38e38,true⟩,⟨0x040000dc9a38e38e0000000000000000040000dc1a71c71c,true⟩⟩,⟨⟨0x0400008fa557c828000000000000000004000088ac095602,true⟩,⟨0x040000c8e9f4da9a0000000000000000040000bbbfc9a690,true⟩⟩⟩
def q98xRight : Cubes := ⟨⟨⟨0x040002a00000000000000000000000000400027000000000,true⟩,⟨0x040002d0000000000000000000000000040002a000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400009999999999,true⟩,⟨0x04000099999999990000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000dc9a38e38e0000000000000000040000dc1a71c71c,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x0400008fa557c828000000000000000004000088ac095602,true⟩,⟨0x040000c8e9f4da9a0000000000000000040000bbbfc9a690,true⟩⟩⟩
theorem q98xCheck : q98xContract.branchTo 2 .small q98xInput .k ⟨0x04000046cb8e38e4000000000000000004000047cb1c71c8,true⟩ ⟨0x0400002851eb851e00000000000000000400002666666667,true⟩ q98xLeft q98xRight = true := by decide +kernel
theorem q98xDone (hl : Solved p13 .small 79 2 q98xLeft) (hr : Solved p13 .small 79 2 q98xRight) : Solved p13 .small 80 2 q98xInput := q98xContractValid.branchTo q98xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall13
