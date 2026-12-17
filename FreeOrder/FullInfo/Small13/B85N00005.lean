import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q184xRead1 : Source := ⟨0x0c0000000000000000000000000000000000,0x04000078ed03a63600000000000000000400010000000000,0x04000078ed03c67e00000000000000000400010000000000⟩
private theorem q184xRead1Ok : q184xRead1.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead2 : Source := ⟨0x0180000000000000000000000000000000c00,0x040000391f0edc0f000000000000000004000078ed03a636,0x040000391f0ef998000000000000000004000078ed03c67e⟩
private theorem q184xRead2Ok : q184xRead2.Valid 2 Sample.v :=
  ((Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead3 : Source := ⟨0x026000000000000000000000000000000000,0x040000dcaf9032df00000000000000000400010000000000,0x040000dcaf903ef000000000000000000400010000000000⟩
private theorem q184xRead3Ok : q184xRead3.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=96) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead4 : Source := ⟨0x026100000000000000000000000000000001,0x040000dca1c5a8300000000000000000040000fff0007ffc,0x040000dca1c5b4450000000000000000040000fff0008001⟩
private theorem q184xRead4Ok : q184xRead4.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=97) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead5 : Source := ⟨0x07700000000000000000000000000000000,0x040000f8ab646c2c00000000000000000400010000000000,0x040000f8ab646ede00000000000000000400010000000000⟩
private theorem q184xRead5Ok : q184xRead5.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=119) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead6 : Source := ⟨0x07800000000000000000000000000000001,0x040000f89bda32370000000000000000040000fff0007ffc,0x040000f89bda34ef0000000000000000040000fff0008001⟩
private theorem q184xRead6Ok : q184xRead6.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=120) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead7 : Source := ⟨0x07a00000000000000000000000000000000,0x040000f87cc8a81000000000000000000400010000000000,0x040000f87cc8aad300000000000000000400010000000000⟩
private theorem q184xRead7Ok : q184xRead7.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=122) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead8 : Source := ⟨0x015a000000000000000000000000000000c00,0x04000042430b4acd000000000000000004000078ed03a636,0x04000042430b69d6000000000000000004000078ed03c67e⟩
private theorem q184xRead8Ok : q184xRead8.Valid 2 Sample.v :=
  ((Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=416) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead9 : Source := ⟨0x026000000000000000000000000000000000,0x040000869352d26b00000000000000000400008000000000,0x040000869355b31500000000000000000400008000000000⟩
private theorem q184xRead9Ok : q184xRead9.Valid 2 Sample.phi :=
  ((Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.slice (i:=96) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead10 : Source := ⟨0x026000000000000000000000000000000000,0x0400002dfa9d1dc300000000000000000400002aaaaaaaaa,0x0400002dfac102b000000000000000000400002aaaaaaaab⟩
private theorem q184xRead10Ok : q184xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=96) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead11 : Source := ⟨0x026100000000000000000000000000000001,0x0400002dfc1277da00000000000000000400002aaa555555,0x0400002dfc36400700000000000000000400002ab4004001⟩
private theorem q184xRead11Ok : q184xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=97) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead12 : Source := ⟨0x0b85,0x040000a5267f196f,0x040000a526801dd4⟩
private theorem q184xRead12Ok : q184xRead12.Valid 1 Sample.phi :=
  (Grid.certified2816.phi.slice (i:=133) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q184xRead13 : Source := ⟨0x0b8500000000000000000000000000000b85,0x040000a5267f196f0000000000000000040000a5267f196f,0x040000a526801dd40000000000000000040000a526801dd4⟩
private theorem q184xRead13Ok : q184xRead13.Valid 2 Sample.phi :=
  (q184xRead12Ok.append q184xRead12Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q184xRead14 : Source := ⟨0x0b85,0x0400003df35e5f0f,0x0400003df3602e06⟩
private theorem q184xRead14Ok : q184xRead14.Valid 1 Sample.dphi :=
  (Grid.certified2816.dphi.slice (i:=133) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q184xRead15 : Source := ⟨0x0b8500000000000000000000000000000b85,0x0400003df35e5f0f00000000000000000400003df35e5f0f,0x0400003df3602e0600000000000000000400003df3602e06⟩
private theorem q184xRead15Ok : q184xRead15.Valid 2 Sample.dphi :=
  (q184xRead14Ok.append q184xRead14Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q184xRead16 : Source := ⟨0x0b86,0x0400003df571918a,0x0400003df5736037⟩
private theorem q184xRead16Ok : q184xRead16.Valid 1 Sample.dphi :=
  (Grid.certified2816.dphi.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q184xRead17 : Source := ⟨0x0b8600000000000000000000000000000b86,0x0400003df571918a00000000000000000400003df571918a,0x0400003df573603700000000000000000400003df5736037⟩
private theorem q184xRead17Ok : q184xRead17.Valid 2 Sample.dphi :=
  (q184xRead16Ok.append q184xRead16Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q184xRead18 : Source := ⟨0x026000000000000000000000000000000000,0x040000ede7fe57ff00000000000000000400010000000000,0x040000ede7fea94b00000000000000000400010000000000⟩
private theorem q184xRead18Ok : q184xRead18.Valid 2 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=96) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead19 : Source := ⟨0x0b86,0x040000b6788757a6,0x040000b678878411⟩
private theorem q184xRead19Ok : q184xRead19.Valid 1 Sample.sinc :=
  (Grid.certified2816.sinc.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q184xRead20 : Source := ⟨0x0b8600000000000000000000000000000b86,0x040000b6788757a60000000000000000040000b6788757a6,0x040000b6788784110000000000000000040000b678878411⟩
private theorem q184xRead20Ok : q184xRead20.Valid 2 Sample.sinc :=
  (q184xRead19Ok.append q184xRead19Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q184xRead21 : Source := ⟨0x026000000000000000000000000000000000,0x0400007fc3f7117400000000000000000400008000000000,0x0400007fc3f7405b00000000000000000400008000000000⟩
private theorem q184xRead21Ok : q184xRead21.Valid 2 Sample.th :=
  ((Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified512.th.slice (i:=96) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q184xRead22 : Source := ⟨0x0b86,0x0400007abd626520,0x0400007abd628d53⟩
private theorem q184xRead22Ok : q184xRead22.Valid 1 Sample.th :=
  (Grid.certified2816.th.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q184xRead23 : Source := ⟨0x0b8600000000000000000000000000000b86,0x0400007abd62652000000000000000000400007abd626520,0x0400007abd628d5300000000000000000400007abd628d53⟩
private theorem q184xRead23Ok : q184xRead23.Valid 2 Sample.th :=
  (q184xRead22Ok.append q184xRead22Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
def q184xInput : Cubes := ⟨⟨⟨0x040000c00000000000000000000000000400000000000000,true⟩,⟨0x04000180000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000c6e0f123f10000000000000000040000c6e0f123f1,true⟩⟩⟩
def q184xContract : ContractData := ⟨⟨q184xRead1,q184xRead2⟩,⟨⟨0x040000260000000000000000000000000400000000000000,true⟩,⟨q184xRead3,q184xRead4⟩⟩,⟨⟨0x040000077000000000000000000000000400000000000000,true⟩,⟨q184xRead5,q184xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558⟩,⟨q184xRead7,q184xRead8⟩,⟨⟨q184xRead9,⟨q184xRead10,q184xRead11⟩⟩,⟨q184xRead13,⟨q184xRead15,q184xRead17⟩⟩⟩,⟨q184xRead18,q184xRead20⟩,⟨q184xRead21,q184xRead23⟩,⟨⟨0x0400011261ea32f900000000000000000400010000000000,0x0400112bf257fac900000000000000000400010000000000⟩,⟨0x040000b471ba009d0000000000000000040000b1c71c71c5,0x040001a7ac06daed00000000000000000400016a3a882876⟩,⟨0x040001000000000000000000000000000400010000000000,0x040004d9bc17b6cf00000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000b4da7adfe50000000000000000040000b504f333f9,true⟩⟩⟩
theorem q184xContractValid : q184xContract.Valid 2 := ⟨⟨q184xRead1Ok,q184xRead2Ok⟩,⟨q184xRead3Ok,q184xRead4Ok⟩,⟨q184xRead5Ok,q184xRead6Ok⟩,⟨q184xRead7Ok,q184xRead8Ok⟩,⟨⟨q184xRead9Ok,⟨q184xRead10Ok,q184xRead11Ok⟩⟩,⟨q184xRead13Ok,⟨q184xRead15Ok,q184xRead17Ok⟩⟩⟩,⟨q184xRead18Ok,q184xRead20Ok⟩,⟨q184xRead21Ok,q184xRead23Ok⟩⟩
def q184xLeft : Cubes := ⟨⟨⟨0x040000c00000000000000000000000000400000000000000,true⟩,⟨0x04000180000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x04000034c71c71c600000000000000000400000000000000,true⟩,⟨0x0400009a638e38e300000000000000000400008000000000,true⟩⟩,⟨⟨0x04000004750ee98100000000000000000400000000000000,true⟩,⟨0x040000b4c8efcd3c00000000000000000400008712fc59ca,true⟩⟩⟩
def q184xRight : Cubes := ⟨⟨⟨0x040000c00000000000000000000000000400000000000000,true⟩,⟨0x04000180000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x0400009a638e38e300000000000000000400008000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩,⟨⟨0x04000004750ee98100000000000000000400000000000000,true⟩,⟨0x040000b4c8efcd3c00000000000000000400008712fc59ca,true⟩⟩⟩
theorem q184xCheck : q184xContract.branchTo 2 .small q184xInput .k ⟨0x040000cb38e38e3a00000000000000000400010000000000,true⟩ ⟨0x040000600000000100000000000000000400006000000001,true⟩ q184xLeft q184xRight = true := by decide +kernel
theorem q184xDone (hl : Solved p13 .small 84 2 q184xLeft) (hr : Solved p13 .small 84 2 q184xRight) : Solved p13 .small 85 2 q184xInput := q184xContractValid.branchTo q184xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall13
