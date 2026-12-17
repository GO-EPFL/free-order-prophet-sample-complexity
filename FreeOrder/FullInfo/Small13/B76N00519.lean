import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q9xRead1 : Source := ⟨0x0c00,0x04000078ed03a636,0x04000078ed03c67e⟩
private theorem q9xRead1Ok : q9xRead1.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead2 : Source := ⟨0x0c0000000000000000000000000000000c00,0x04000078ed03a636000000000000000004000078ed03a636,0x04000078ed03c67e000000000000000004000078ed03c67e⟩
private theorem q9xRead2Ok : q9xRead2.Valid 2 Sample.v :=
  (q9xRead1Ok.append q9xRead1Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead3 : Source := ⟨0x0d80,0x0400006e1aaea60b,0x0400006e1aaec6f4⟩
private theorem q9xRead3Ok : q9xRead3.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=384) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead4 : Source := ⟨0x0d8000000000000000000000000000000d80,0x0400006e1aaea60b00000000000000000400006e1aaea60b,0x0400006e1aaec6f400000000000000000400006e1aaec6f4⟩
private theorem q9xRead4Ok : q9xRead4.Valid 2 Sample.v :=
  (q9xRead3Ok.append q9xRead3Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead5 : Source := ⟨0x03c8,0x040000ca1e15e3e2,0x040000ca1e15f568⟩
private theorem q9xRead5Ok : q9xRead5.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=456) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead6 : Source := ⟨0x03c8000000000000000000000000000003c8,0x040000ca1e15e3e20000000000000000040000ca1e15e3e2,0x040000ca1e15f5680000000000000000040000ca1e15f568⟩
private theorem q9xRead6Ok : q9xRead6.Valid 2 Sample.v :=
  (q9xRead5Ok.append q9xRead5Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead7 : Source := ⟨0x03c9,0x040000ca1174678f,0x040000ca11747919⟩
private theorem q9xRead7Ok : q9xRead7.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=457) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead8 : Source := ⟨0x03c9000000000000000000000000000003c9,0x040000ca1174678f0000000000000000040000ca1174678f,0x040000ca117479190000000000000000040000ca11747919⟩
private theorem q9xRead8Ok : q9xRead8.Valid 2 Sample.v :=
  (q9xRead7Ok.append q9xRead7Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead9 : Source := ⟨0x077,0x040000f8ab646c2c,0x040000f8ab646ede⟩
private theorem q9xRead9Ok : q9xRead9.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=119) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead10 : Source := ⟨0x07700000000000000000000000000000077,0x040000f8ab646c2c0000000000000000040000f8ab646c2c,0x040000f8ab646ede0000000000000000040000f8ab646ede⟩
private theorem q9xRead10Ok : q9xRead10.Valid 2 Sample.v :=
  (q9xRead9Ok.append q9xRead9Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead11 : Source := ⟨0x078,0x040000f89bda3237,0x040000f89bda34ef⟩
private theorem q9xRead11Ok : q9xRead11.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=120) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead12 : Source := ⟨0x07800000000000000000000000000000078,0x040000f89bda32370000000000000000040000f89bda3237,0x040000f89bda34ef0000000000000000040000f89bda34ef⟩
private theorem q9xRead12Ok : q9xRead12.Valid 2 Sample.v :=
  (q9xRead11Ok.append q9xRead11Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead13 : Source := ⟨0x0838,0x0400009929d6ffed,0x0400009929d71c44⟩
private theorem q9xRead13Ok : q9xRead13.Valid 1 Sample.v :=
  (Grid.verified2048.1.slice (i:=56) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead14 : Source := ⟨0x083800000000000000000000000000000838,0x0400009929d6ffed00000000000000000400009929d6ffed,0x0400009929d71c4400000000000000000400009929d71c44⟩
private theorem q9xRead14Ok : q9xRead14.Valid 2 Sample.v :=
  (q9xRead13Ok.append q9xRead13Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead15 : Source := ⟨0x09b8,0x0400008b74f7260f,0x0400008b74f7446e⟩
private theorem q9xRead15Ok : q9xRead15.Valid 1 Sample.v :=
  (Grid.verified2048.1.slice (i:=440) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead16 : Source := ⟨0x09b8000000000000000000000000000009b8,0x0400008b74f7260f00000000000000000400008b74f7260f,0x0400008b74f7446e00000000000000000400008b74f7446e⟩
private theorem q9xRead16Ok : q9xRead16.Valid 2 Sample.v :=
  (q9xRead15Ok.append q9xRead15Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead17 : Source := ⟨0x03c8,0x0400008ab55737e2,0x0400008ab5592f36⟩
private theorem q9xRead17Ok : q9xRead17.Valid 1 Sample.phi :=
  (Grid.certified768.phi.slice (i:=200) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead18 : Source := ⟨0x03c8000000000000000000000000000003c8,0x0400008ab55737e200000000000000000400008ab55737e2,0x0400008ab5592f3600000000000000000400008ab5592f36⟩
private theorem q9xRead18Ok : q9xRead18.Valid 2 Sample.phi :=
  (q9xRead17Ok.append q9xRead17Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead19 : Source := ⟨0x03c8,0x0400003015d690dc,0x0400003015e53d1c⟩
private theorem q9xRead19Ok : q9xRead19.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=200) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead20 : Source := ⟨0x03c8000000000000000000000000000003c8,0x0400003015d690dc00000000000000000400003015d690dc,0x0400003015e53d1c00000000000000000400003015e53d1c⟩
private theorem q9xRead20Ok : q9xRead20.Valid 2 Sample.dphi :=
  (q9xRead19Ok.append q9xRead19Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead21 : Source := ⟨0x03c9,0x0400003017606032,0x04000030176f04ca⟩
private theorem q9xRead21Ok : q9xRead21.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=201) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead22 : Source := ⟨0x03c9000000000000000000000000000003c9,0x040000301760603200000000000000000400003017606032,0x04000030176f04ca000000000000000004000030176f04ca⟩
private theorem q9xRead22Ok : q9xRead22.Valid 2 Sample.dphi :=
  (q9xRead21Ok.append q9xRead21Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead23 : Source := ⟨0x03c8,0x040000e3ffa3158d,0x040000e3ffa35fb5⟩
private theorem q9xRead23Ok : q9xRead23.Valid 1 Sample.sinc :=
  (Grid.certified768.sinc.slice (i:=200) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead24 : Source := ⟨0x03c8000000000000000000000000000003c8,0x040000e3ffa3158d0000000000000000040000e3ffa3158d,0x040000e3ffa35fb50000000000000000040000e3ffa35fb5⟩
private theorem q9xRead24Ok : q9xRead24.Valid 2 Sample.sinc :=
  (q9xRead23Ok.append q9xRead23Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead25 : Source := ⟨0x03c9,0x040000e3f8cb0305,0x040000e3f8cb4d2a⟩
private theorem q9xRead25Ok : q9xRead25.Valid 1 Sample.sinc :=
  (Grid.certified768.sinc.slice (i:=201) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead26 : Source := ⟨0x03c9000000000000000000000000000003c9,0x040000e3f8cb03050000000000000000040000e3f8cb0305,0x040000e3f8cb4d2a0000000000000000040000e3f8cb4d2a⟩
private theorem q9xRead26Ok : q9xRead26.Valid 2 Sample.sinc :=
  (q9xRead25Ok.append q9xRead25Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead27 : Source := ⟨0x03c8,0x0400007f685609ee,0x0400007f68563840⟩
private theorem q9xRead27Ok : q9xRead27.Valid 1 Sample.th :=
  (Grid.certified768.th.slice (i:=200) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead28 : Source := ⟨0x03c8000000000000000000000000000003c8,0x0400007f685609ee00000000000000000400007f685609ee,0x0400007f6856384000000000000000000400007f68563840⟩
private theorem q9xRead28Ok : q9xRead28.Valid 2 Sample.th :=
  (q9xRead27Ok.append q9xRead27Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q9xRead29 : Source := ⟨0x03c9,0x0400007f680639ae,0x0400007f68066801⟩
private theorem q9xRead29Ok : q9xRead29.Valid 1 Sample.th :=
  (Grid.certified768.th.slice (i:=201) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q9xRead30 : Source := ⟨0x03c9000000000000000000000000000003c9,0x0400007f680639ae00000000000000000400007f680639ae,0x0400007f6806680100000000000000000400007f68066801⟩
private theorem q9xRead30Ok : q9xRead30.Valid 2 Sample.th :=
  (q9xRead29Ok.append q9xRead29Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
def q9xInput : Cubes := ⟨⟨⟨0x040000c0000000000000000000000000040000c000000000,true⟩,⟨0x040000d8000000000000000000000000040000d800000000,true⟩⟩,⟨⟨0x040000999999999900000000000000000400009999999999,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x04000034c71c71c6000000000000000004000034c71c71c6,true⟩,⟨0x0400004e2e38e38d00000000000000000400004e2e38e38d,true⟩⟩,⟨⟨0x0400006d25d081af000000000000000004000050a3e67fdb,true⟩,⟨0x0400007fcd50034000000000000000000400006d25d081af,true⟩⟩⟩
def q9xContract : ContractData := ⟨⟨q9xRead2,q9xRead4⟩,⟨⟨0x0400003c8000000000000000000000000400003c80000000,true⟩,⟨q9xRead6,q9xRead8⟩⟩,⟨⟨0x040000077000000000000000000000000400000770000000,true⟩,⟨q9xRead10,q9xRead12⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040001aaaaaaaaad0000000000000000040001aaaaaaaaad⟩,⟨q9xRead14,q9xRead16⟩,⟨⟨q9xRead18,⟨q9xRead20,q9xRead22⟩⟩,⟨q9xRead18,⟨q9xRead20,q9xRead22⟩⟩⟩,⟨q9xRead24,q9xRead26⟩,⟨q9xRead28,q9xRead30⟩,⟨⟨0x0400016c07088cf000000000000000000400016c07088cf0,0x0400018eba15b8db00000000000000000400018eba15b8db⟩,⟨0x0400007c53accb8700000000000000000400007c53accb87,0x0400009a5cfcbc5d00000000000000000400009a5cfcbc5d⟩,⟨0x0400034643c36c2700000000000000000400034643c36c27,0x0400030beebc61df00000000000000000400030beebc61df⟩,⟨0x040000ca103da1110000000000000000040000ca103da111,true⟩,⟨0x0400006777fd968200000000000000000400006777fd9682,true⟩⟩⟩
theorem q9xContractValid : q9xContract.Valid 2 := ⟨⟨q9xRead2Ok,q9xRead4Ok⟩,⟨q9xRead6Ok,q9xRead8Ok⟩,⟨q9xRead10Ok,q9xRead12Ok⟩,⟨q9xRead14Ok,q9xRead16Ok⟩,⟨⟨q9xRead18Ok,⟨q9xRead20Ok,q9xRead22Ok⟩⟩,⟨q9xRead18Ok,⟨q9xRead20Ok,q9xRead22Ok⟩⟩⟩,⟨q9xRead24Ok,q9xRead26Ok⟩,⟨q9xRead28Ok,q9xRead30Ok⟩⟩
theorem q9xCheck : q9xContract.empty 2 .small q9xInput = true := by decide +kernel
theorem q9xDone  : Solved p13 .small 76 2 q9xInput := q9xContractValid.empty q9xCheck
end FreeOrder.FullInfo.Packed.GenSmall13
