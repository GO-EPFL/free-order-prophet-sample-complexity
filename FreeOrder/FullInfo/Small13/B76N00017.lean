import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q3xRead1 : Source := ⟨0x0c0,0x040000f446e356a7,0x040000f446e35ae8⟩
private theorem q3xRead1Ok : q3xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=192) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead2 : Source := ⟨0x0c0000000000000000000000000000000c0,0x040000f446e356a70000000000000000040000f446e356a7,0x040000f446e35ae80000000000000000040000f446e35ae8⟩
private theorem q3xRead2Ok : q3xRead2.Valid 2 Sample.v :=
  (q3xRead1Ok.append q3xRead1Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead3 : Source := ⟨0x0180,0x040000e91734fe52,0x040000e91735066c⟩
private theorem q3xRead3Ok : q3xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead4 : Source := ⟨0x018000000000000000000000000000000180,0x040000e91734fe520000000000000000040000e91734fe52,0x040000e91735066c0000000000000000040000e91735066c⟩
private theorem q3xRead4Ok : q3xRead4.Valid 2 Sample.v :=
  (q3xRead3Ok.append q3xRead3Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead5 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q3xRead5Ok : q3xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead6 : Source := ⟨0x0,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩
private theorem q3xRead6Ok : q3xRead6.Valid 2 Sample.v :=
  (q3xRead5Ok.append q3xRead5Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead7 : Source := ⟨0x01,0x040000fff0007ffc,0x040000fff0008001⟩
private theorem q3xRead7Ok : q3xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead8 : Source := ⟨0x0100000000000000000000000000000001,0x040000fff0007ffc0000000000000000040000fff0007ffc,0x040000fff00080010000000000000000040000fff0008001⟩
private theorem q3xRead8Ok : q3xRead8.Valid 2 Sample.v :=
  (q3xRead7Ok.append q3xRead7Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead9 : Source := ⟨0x07,0x040000ff90187c5e,0x040000ff90187c88⟩
private theorem q3xRead9Ok : q3xRead9.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=7) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead10 : Source := ⟨0x0700000000000000000000000000000007,0x040000ff90187c5e0000000000000000040000ff90187c5e,0x040000ff90187c880000000000000000040000ff90187c88⟩
private theorem q3xRead10Ok : q3xRead10.Valid 2 Sample.v :=
  (q3xRead9Ok.append q3xRead9Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead11 : Source := ⟨0x0,0x0400008000000000,0x0400008000000000⟩
private theorem q3xRead11Ok : q3xRead11.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead12 : Source := ⟨0x0,0x040000800000000000000000000000000400008000000000,0x040000800000000000000000000000000400008000000000⟩
private theorem q3xRead12Ok : q3xRead12.Valid 2 Sample.phi :=
  (q3xRead11Ok.append q3xRead11Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead13 : Source := ⟨0x0,0x0400002aaaaaaaaa,0x0400002aaaaaaaab⟩
private theorem q3xRead13Ok : q3xRead13.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead14 : Source := ⟨0x0,0x0400002aaaaaaaaa00000000000000000400002aaaaaaaaa,0x0400002aaaaaaaab00000000000000000400002aaaaaaaab⟩
private theorem q3xRead14Ok : q3xRead14.Valid 2 Sample.dphi :=
  (q3xRead13Ok.append q3xRead13Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead15 : Source := ⟨0x01,0x0400002aaa555555,0x0400002ab4004001⟩
private theorem q3xRead15Ok : q3xRead15.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead16 : Source := ⟨0x0100000000000000000000000000000001,0x0400002aaa55555500000000000000000400002aaa555555,0x0400002ab400400100000000000000000400002ab4004001⟩
private theorem q3xRead16Ok : q3xRead16.Valid 2 Sample.dphi :=
  (q3xRead15Ok.append q3xRead15Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead17 : Source := ⟨0x0b8,0x04000081f03422c8,0x04000081f03cc391⟩
private theorem q3xRead17Ok : q3xRead17.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=184) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead18 : Source := ⟨0x0b8000000000000000000000000000000b8,0x04000081f03422c8000000000000000004000081f03422c8,0x04000081f03cc391000000000000000004000081f03cc391⟩
private theorem q3xRead18Ok : q3xRead18.Valid 2 Sample.phi :=
  (q3xRead17Ok.append q3xRead17Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead19 : Source := ⟨0x0b8,0x0400002ba2e319a6,0x0400002ba45a9bd4⟩
private theorem q3xRead19Ok : q3xRead19.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=184) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead20 : Source := ⟨0x0b8000000000000000000000000000000b8,0x0400002ba2e319a600000000000000000400002ba2e319a6,0x0400002ba45a9bd400000000000000000400002ba45a9bd4⟩
private theorem q3xRead20Ok : q3xRead20.Valid 2 Sample.dphi :=
  (q3xRead19Ok.append q3xRead19Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead21 : Source := ⟨0x0b9,0x0400002ba44308e8,0x0400002ba5b6b26c⟩
private theorem q3xRead21Ok : q3xRead21.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=185) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead22 : Source := ⟨0x0b9000000000000000000000000000000b9,0x0400002ba44308e800000000000000000400002ba44308e8,0x0400002ba5b6b26c00000000000000000400002ba5b6b26c⟩
private theorem q3xRead22Ok : q3xRead22.Valid 2 Sample.dphi :=
  (q3xRead21Ok.append q3xRead21Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead23 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q3xRead23Ok : q3xRead23.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead24 : Source := ⟨0x0,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩
private theorem q3xRead24Ok : q3xRead24.Valid 2 Sample.sinc :=
  (q3xRead23Ok.append q3xRead23Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead25 : Source := ⟨0x0b9,0x040000fa4e081717,0x040000fa4e0871e8⟩
private theorem q3xRead25Ok : q3xRead25.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=185) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead26 : Source := ⟨0x0b9000000000000000000000000000000b9,0x040000fa4e0817170000000000000000040000fa4e081717,0x040000fa4e0871e80000000000000000040000fa4e0871e8⟩
private theorem q3xRead26Ok : q3xRead26.Valid 2 Sample.sinc :=
  (q3xRead25Ok.append q3xRead25Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead27 : Source := ⟨0x0,0x0400008000000000,0x0400008000000000⟩
private theorem q3xRead27Ok : q3xRead27.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead28 : Source := ⟨0x0,0x040000800000000000000000000000000400008000000000,0x040000800000000000000000000000000400008000000000⟩
private theorem q3xRead28Ok : q3xRead28.Valid 2 Sample.th :=
  (q3xRead27Ok.append q3xRead27Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q3xRead29 : Source := ⟨0x0b9,0x0400007ffa6e1ef3,0x0400007ffa6e4e71⟩
private theorem q3xRead29Ok : q3xRead29.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=185) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q3xRead30 : Source := ⟨0x0b9000000000000000000000000000000b9,0x0400007ffa6e1ef300000000000000000400007ffa6e1ef3,0x0400007ffa6e4e7100000000000000000400007ffa6e4e71⟩
private theorem q3xRead30Ok : q3xRead30.Valid 2 Sample.th :=
  (q3xRead29Ok.append q3xRead29Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
def q3xInput : Cubes := ⟨⟨⟨0x0400000c0000000000000000000000000400000c00000000,true⟩,⟨0x040000180000000000000000000000000400001800000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000100000000000000000000000000400001000000000,true⟩⟩,⟨⟨0x0400000b746580d700000000000000000400000000000000,true⟩,⟨0x04000016e8cb01ae00000000000000000400000b746580d7,true⟩⟩⟩
def q3xContract : ContractData := ⟨⟨q3xRead2,q3xRead4⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q3xRead6,q3xRead8⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q3xRead6,q3xRead8⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558⟩,⟨q3xRead10,q3xRead4⟩,⟨⟨q3xRead12,⟨q3xRead14,q3xRead16⟩⟩,⟨q3xRead18,⟨q3xRead20,q3xRead22⟩⟩⟩,⟨q3xRead24,q3xRead26⟩,⟨q3xRead28,q3xRead30⟩,⟨⟨0x040005d954bb423d0000000000000000040005d954bb423d,0x04010b2abf633f0c000000000000000004010b2abf633f0c⟩,⟨0x040000b1f1c71b940000000000000000040000b1f1c71b94,0x04000117285332f8000000000000000004000117285332f8⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x0400002d413cccfe00000000000000000400002d413cccfe,true⟩⟩⟩
theorem q3xContractValid : q3xContract.Valid 2 := ⟨⟨q3xRead2Ok,q3xRead4Ok⟩,⟨q3xRead6Ok,q3xRead8Ok⟩,⟨q3xRead6Ok,q3xRead8Ok⟩,⟨q3xRead10Ok,q3xRead4Ok⟩,⟨⟨q3xRead12Ok,⟨q3xRead14Ok,q3xRead16Ok⟩⟩,⟨q3xRead18Ok,⟨q3xRead20Ok,q3xRead22Ok⟩⟩⟩,⟨q3xRead24Ok,q3xRead26Ok⟩,⟨q3xRead28Ok,q3xRead30Ok⟩⟩
def q3xLeft : Cubes := ⟨⟨⟨0x0400000c0000000000000000000000000400000c00000000,true⟩,⟨0x040000180000000000000000000000000400001800000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000080000000000000000000000000400000800000000,true⟩⟩,⟨⟨0x0400000b746580d700000000000000000400000000000000,true⟩,⟨0x04000016e8cb01ae00000000000000000400000b746580d7,true⟩⟩⟩
def q3xRight : Cubes := ⟨⟨⟨0x0400000c0000000000000000000000000400000c00000000,true⟩,⟨0x040000180000000000000000000000000400001800000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000080000000000000000000000000400000800000000,true⟩,⟨0x040000100000000000000000000000000400001000000000,true⟩⟩,⟨⟨0x0400000b746580d700000000000000000400000000000000,true⟩,⟨0x04000016e8cb01ae00000000000000000400000b746580d7,true⟩⟩⟩
theorem q3xCheck : q3xContract.branchTo 2 .small q3xInput .k ⟨0x040000140000000000000000000000000400001400000000,true⟩ ⟨0x040000099999999900000000000000000400000999999999,true⟩ q3xLeft q3xRight = true := by decide +kernel
theorem q3xDone (hl : Solved p13 .small 75 2 q3xLeft) (hr : Solved p13 .small 75 2 q3xRight) : Solved p13 .small 76 2 q3xInput := q3xContractValid.branchTo q3xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall13
