import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q200xRead1 : Source := ⟨0x0600000000000000000000000000000000000,0x04000000a2728f3200000000000000000400010000000000,0x04000000a272906d00000000000000000400010000000000⟩
private theorem q200xRead1Ok : q200xRead1.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead2 : Source := ⟨0x0c00000000000000000000000000000006000,0x0400000000671530000000000000000004000000a2728f32,0x0400000000671533000000000000000004000000a272906d⟩
private theorem q200xRead2Ok : q200xRead2.Valid 2 Sample.v :=
  ((Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead3 : Source := ⟨0x053b00000000000000000000000000000000,0x040000b89d77891b00000000000000000400010000000000,0x040000b89d779f1800000000000000000400010000000000⟩
private theorem q200xRead3Ok : q200xRead3.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=315) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead4 : Source := ⟨0x053c00000000000000000000000000000001,0x040000b891ee0dee0000000000000000040000fff0007ffc,0x040000b891ee23ee0000000000000000040000fff0008001⟩
private theorem q200xRead4Ok : q200xRead4.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=316) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead5 : Source := ⟨0x02a000000000000000000000000000000000,0x040000d943ae456600000000000000000400010000000000,0x040000d943ae528600000000000000000400010000000000⟩
private theorem q200xRead5Ok : q200xRead5.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=160) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead6 : Source := ⟨0x02a100000000000000000000000000000001,0x040000d9361a77200000000000000000040000fff0007ffc,0x040000d9361a84450000000000000000040000fff0008001⟩
private theorem q200xRead6Ok : q200xRead6.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=161) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead7 : Source := ⟨0x0547a00000000000000000000000000000000,0x040000014dcf2aa000000000000000000400010000000000,0x040000014dcf2cdc00000000000000000400010000000000⟩
private theorem q200xRead7Ok : q200xRead7.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified21504.1.slice (i:=122) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead8 : Source := ⟨0x0bac500000000000000000000000000006000,0x04000000008ef110000000000000000004000000a2728f32,0x04000000008ef113000000000000000004000000a272906d⟩
private theorem q200xRead8Ok : q200xRead8.Valid 2 Sample.v :=
  ((Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified47616.1.slice (i:=197) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead9 : Source := ⟨0x053b00000000000000000000000000000000,0x0400008f2aa5fa3400000000000000000400008000000000,0x0400008f2aa785c300000000000000000400008000000000⟩
private theorem q200xRead9Ok : q200xRead9.Valid 2 Sample.phi :=
  ((Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified1280.phi.slice (i:=59) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead10 : Source := ⟨0x053b00000000000000000000000000000000,0x040000326094a5ff00000000000000000400002aaaaaaaaa,0x04000032609c8e7900000000000000000400002aaaaaaaab⟩
private theorem q200xRead10Ok : q200xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=59) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead11 : Source := ⟨0x053c00000000000000000000000000000001,0x040000326234ddae00000000000000000400002aaa555555,0x04000032623cc36500000000000000000400002ab4004001⟩
private theorem q200xRead11Ok : q200xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=60) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead12 : Source := ⟨0x0b85,0x040000a5267f196f,0x040000a526801dd4⟩
private theorem q200xRead12Ok : q200xRead12.Valid 1 Sample.phi :=
  (Grid.certified2816.phi.slice (i:=133) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q200xRead13 : Source := ⟨0x0b8500000000000000000000000000000b85,0x040000a5267f196f0000000000000000040000a5267f196f,0x040000a526801dd40000000000000000040000a526801dd4⟩
private theorem q200xRead13Ok : q200xRead13.Valid 2 Sample.phi :=
  (q200xRead12Ok.append q200xRead12Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q200xRead14 : Source := ⟨0x0b85,0x0400003df35e5f0f,0x0400003df3602e06⟩
private theorem q200xRead14Ok : q200xRead14.Valid 1 Sample.dphi :=
  (Grid.certified2816.dphi.slice (i:=133) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q200xRead15 : Source := ⟨0x0b8500000000000000000000000000000b85,0x0400003df35e5f0f00000000000000000400003df35e5f0f,0x0400003df3602e0600000000000000000400003df3602e06⟩
private theorem q200xRead15Ok : q200xRead15.Valid 2 Sample.dphi :=
  (q200xRead14Ok.append q200xRead14Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q200xRead16 : Source := ⟨0x0b86,0x0400003df571918a,0x0400003df5736037⟩
private theorem q200xRead16Ok : q200xRead16.Valid 1 Sample.dphi :=
  (Grid.certified2816.dphi.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q200xRead17 : Source := ⟨0x0b8600000000000000000000000000000b86,0x0400003df571918a00000000000000000400003df571918a,0x0400003df573603700000000000000000400003df5736037⟩
private theorem q200xRead17Ok : q200xRead17.Valid 2 Sample.dphi :=
  (q200xRead16Ok.append q200xRead16Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q200xRead18 : Source := ⟨0x053b00000000000000000000000000000000,0x040000da5dc82f2000000000000000000400010000000000,0x040000da5dc8726400000000000000000400010000000000⟩
private theorem q200xRead18Ok : q200xRead18.Valid 2 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified1280.sinc.slice (i:=59) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead19 : Source := ⟨0x0b86,0x040000b6788757a6,0x040000b678878411⟩
private theorem q200xRead19Ok : q200xRead19.Valid 1 Sample.sinc :=
  (Grid.certified2816.sinc.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q200xRead20 : Source := ⟨0x0b8600000000000000000000000000000b86,0x040000b6788757a60000000000000000040000b6788757a6,0x040000b6788784110000000000000000040000b678878411⟩
private theorem q200xRead20Ok : q200xRead20.Valid 2 Sample.sinc :=
  (q200xRead19Ok.append q200xRead19Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q200xRead21 : Source := ⟨0x053b00000000000000000000000000000000,0x0400007edf44a3b800000000000000000400008000000000,0x0400007edf44d12400000000000000000400008000000000⟩
private theorem q200xRead21Ok : q200xRead21.Valid 2 Sample.th :=
  ((Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified1280.th.slice (i:=59) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q200xRead22 : Source := ⟨0x0b86,0x0400007abd626520,0x0400007abd628d53⟩
private theorem q200xRead22Ok : q200xRead22.Valid 1 Sample.th :=
  (Grid.certified2816.th.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q200xRead23 : Source := ⟨0x0b8600000000000000000000000000000b86,0x0400007abd62652000000000000000000400007abd626520,0x0400007abd628d5300000000000000000400007abd628d53⟩
private theorem q200xRead23Ok : q200xRead23.Valid 2 Sample.th :=
  (q200xRead22Ok.append q200xRead22Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
def q200xInput : Cubes := ⟨⟨⟨0x040006000000000000000000000000000400000000000000,true⟩,⟨0x04000c000000000000000000000000000400060000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000ffff98ead00000000000000000040000ffff98ead0,true⟩⟩⟩
def q200xContract : ContractData := ⟨⟨q200xRead1,q200xRead2⟩,⟨⟨0x04000053b000000000000000000000000400000000000000,true⟩,⟨q200xRead3,q200xRead4⟩⟩,⟨⟨0x0400002a0000000000000000000000000400000000000000,true⟩,⟨q200xRead5,q200xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558⟩,⟨q200xRead7,q200xRead8⟩,⟨⟨q200xRead9,⟨q200xRead10,q200xRead11⟩⟩,⟨q200xRead13,⟨q200xRead15,q200xRead17⟩⟩⟩,⟨q200xRead18,q200xRead20⟩,⟨q200xRead21,q200xRead23⟩,⟨⟨0x040001000000004f00000000000000000400010000000000,0x0400010001b317a800000000000000000400010000000000⟩,⟨0x040000cd8985472a0000000000000000040000b1c71c71c5,0x04000135df881e2100000000000000000400021403bce493⟩,⟨0x040001000000000000000000000000000400010000000000,0x04000233d5b1aca400000000000000000400010000000000⟩,⟨0x040000b89b4b621f00000000000000000400000000000000,true⟩,⟨0x040000b43855a1d20000000000000000040000b504f333f9,true⟩⟩⟩
theorem q200xContractValid : q200xContract.Valid 2 := ⟨⟨q200xRead1Ok,q200xRead2Ok⟩,⟨q200xRead3Ok,q200xRead4Ok⟩,⟨q200xRead5Ok,q200xRead6Ok⟩,⟨q200xRead7Ok,q200xRead8Ok⟩,⟨⟨q200xRead9Ok,⟨q200xRead10Ok,q200xRead11Ok⟩⟩,⟨q200xRead13Ok,⟨q200xRead15Ok,q200xRead17Ok⟩⟩⟩,⟨q200xRead18Ok,q200xRead20Ok⟩,⟨q200xRead21Ok,q200xRead23Ok⟩⟩
def q200xLeft : Cubes := ⟨⟨⟨0x040006000000000000000000000000000400000000000000,true⟩,⟨0x040009000000000000000000000000000400030000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000743b8e38e300000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000062a7142c1200000000000000000400000000000000,true⟩,⟨0x040000da5d615d340000000000000000040000ff5d8d70ce,true⟩⟩⟩
def q200xRight : Cubes := ⟨⟨⟨0x040009000000000000000000000000000400030000000000,true⟩,⟨0x04000c000000000000000000000000000400060000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000743b8e38e300000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000062a7142c1200000000000000000400000000000000,true⟩,⟨0x040000da5d615d340000000000000000040000ff5d8d70ce,true⟩⟩⟩
theorem q200xCheck : q200xContract.branchTo 2 .small q200xInput .r ⟨0x0400008bc471c71d00000000000000000400010000000000,true⟩ ⟨0x040000600000000100000000000000000400006000000001,true⟩ q200xLeft q200xRight = true := by decide +kernel
theorem q200xDone (hl : Solved p13 .small 87 2 q200xLeft) (hr : Solved p13 .small 87 2 q200xRight) : Solved p13 .small 88 2 q200xInput := q200xContractValid.branchTo q200xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall13
