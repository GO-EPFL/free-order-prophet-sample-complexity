import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q136xRead1 : Source := ⟨0x0600,0x040000aff230a81e,0x040000aff230c012⟩
private theorem q136xRead1Ok : q136xRead1.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q136xRead2 : Source := ⟨0x060000000000000000000000000000000600,0x040000aff230a81e0000000000000000040000aff230a81e,0x040000aff230c0120000000000000000040000aff230c012⟩
private theorem q136xRead2Ok : q136xRead2.Valid 2 Sample.v :=
  (q136xRead1Ok.append q136xRead1Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q136xRead3 : Source := ⟨0x0c00,0x04000078ed03a636,0x04000078ed03c67e⟩
private theorem q136xRead3Ok : q136xRead3.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q136xRead4 : Source := ⟨0x0c0000000000000000000000000000000c00,0x04000078ed03a636000000000000000004000078ed03a636,0x04000078ed03c67e000000000000000004000078ed03c67e⟩
private theorem q136xRead4Ok : q136xRead4.Valid 2 Sample.v :=
  (q136xRead3Ok.append q136xRead3Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q136xRead5 : Source := ⟨0x0f,0x040000ff10705cc1,0x040000ff10705d1d⟩
private theorem q136xRead5Ok : q136xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=15) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q136xRead6 : Source := ⟨0x0f0000000000000000000000000000000f,0x040000ff10705cc10000000000000000040000ff10705cc1,0x040000ff10705d1d0000000000000000040000ff10705d1d⟩
private theorem q136xRead6Ok : q136xRead6.Valid 2 Sample.v :=
  (q136xRead5Ok.append q136xRead5Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q136xRead7 : Source := ⟨0x010,0x040000ff007fd53f,0x040000ff007fd5a0⟩
private theorem q136xRead7Ok : q136xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=16) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q136xRead8 : Source := ⟨0x01000000000000000000000000000000010,0x040000ff007fd53f0000000000000000040000ff007fd53f,0x040000ff007fd5a00000000000000000040000ff007fd5a0⟩
private theorem q136xRead8Ok : q136xRead8.Valid 2 Sample.v :=
  (q136xRead7Ok.append q136xRead7Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q136xRead9 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q136xRead9Ok : q136xRead9.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q136xRead10 : Source := ⟨0x0,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩
private theorem q136xRead10Ok : q136xRead10.Valid 2 Sample.v :=
  (q136xRead9Ok.append q136xRead9Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q136xRead11 : Source := ⟨0x01,0x040000fff0007ffc,0x040000fff0008001⟩
private theorem q136xRead11Ok : q136xRead11.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q136xRead12 : Source := ⟨0x0100000000000000000000000000000001,0x040000fff0007ffc0000000000000000040000fff0007ffc,0x040000fff00080010000000000000000040000fff0008001⟩
private theorem q136xRead12Ok : q136xRead12.Valid 2 Sample.v :=
  (q136xRead11Ok.append q136xRead11Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q136xRead13 : Source := ⟨0x03170000000000000000000000000000003d,0x040000d30b0642ee0000000000000000040000fc373b4bf3,0x040000d30b0651e60000000000000000040000fc373b4d5a⟩
private theorem q136xRead13Ok : q136xRead13.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=61) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=279) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead14 : Source := ⟨0x03d00000000000000000000000000000317,0x040000fc373b4bf30000000000000000040000d30b0642ee,0x040000fc373b4d5a0000000000000000040000d30b0651e6⟩
private theorem q136xRead14Ok : q136xRead14.Valid 2 Sample.v :=
  q136xRead13Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q136xRead15 : Source := ⟨0x0bf100000000000000000000000000000a0f,0x040000795e970e7400000000000000000400008886aa3f97,0x040000795e972eb400000000000000000400008886aa5e53⟩
private theorem q136xRead15Ok : q136xRead15.Valid 2 Sample.v :=
  ((Grid.verified2560.1.slice (i:=15) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.slice (i:=497) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead16 : Source := ⟨0x0a0f00000000000000000000000000000bf1,0x0400008886aa3f970000000000000000040000795e970e74,0x0400008886aa5e530000000000000000040000795e972eb4⟩
private theorem q136xRead16Ok : q136xRead16.Valid 2 Sample.v :=
  q136xRead15Ok.ordered (stages:=[⟨1,0x01⟩]) (by decide +kernel)
private def q136xRead17 : Source := ⟨0x01f00000000000000000000000000000000f,0x0400008553b04b6300000000000000000400008027c4d555,0x0400008553b3bc9d000000000000000004000080282c6001⟩
private theorem q136xRead17Ok : q136xRead17.Valid 2 Sample.phi :=
  ((Grid.certified0.phi.slice (i:=15) (m:=1) (by decide +kernel)).append (Grid.certified256.phi.slice (i:=240) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead18 : Source := ⟨0x01f00000000000000000000000000000000f,0x0400002d589f4f6300000000000000000400002ab7ec471c,0x0400002d58d4b89d00000000000000000400002b30347446⟩
private theorem q136xRead18Ok : q136xRead18.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=15) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=240) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead19 : Source := ⟨0x01f100000000000000000000000000000010,0x0400002d5a0e8f2100000000000000000400002ab8d1aaaa,0x0400002d5a43c52f00000000000000000400002b391cd601⟩
private theorem q136xRead19Ok : q136xRead19.Valid 2 Sample.dphi :=
  ((Grid.certified0.dphi.slice (i:=16) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=241) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead20 : Source := ⟨0x05c2000000000000000000000000000002e8,0x04000090d759303c0000000000000000040000881d763868,0x04000090d75aa2cb0000000000000000040000881d78a587⟩
private theorem q136xRead20Ok : q136xRead20.Valid 2 Sample.phi :=
  ((Grid.certified512.phi.slice (i:=232) (m:=1) (by decide +kernel)).append (Grid.certified1280.phi.slice (i:=194) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead21 : Source := ⟨0x05c2000000000000000000000000000002e8,0x040000333e498e0e00000000000000000400002ec2f2e74a,0x040000333e5026f300000000000000000400002ec30b312f⟩
private theorem q136xRead21Ok : q136xRead21.Valid 2 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=232) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=194) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead22 : Source := ⟨0x05c3000000000000000000000000000002e9,0x040000333ff2466b00000000000000000400002ec46fd624,0x040000333ff8dd1000000000000000000400002ec4880fd5⟩
private theorem q136xRead22Ok : q136xRead22.Valid 2 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=195) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead23 : Source := ⟨0x01f00000000000000000000000000000000f,0x040000f11b6e9d080000000000000000040000ff88253666,0x040000f11b6ef0cf0000000000000000040000ff88259889⟩
private theorem q136xRead23Ok : q136xRead23.Valid 2 Sample.sinc :=
  ((Grid.certified0.sinc.slice (i:=15) (m:=1) (by decide +kernel)).append (Grid.certified256.sinc.slice (i:=240) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead24 : Source := ⟨0x05c3000000000000000000000000000002e9,0x040000d6f990cabd0000000000000000040000ea117e2b61,0x040000d6f9910ba70000000000000000040000ea117e79d1⟩
private theorem q136xRead24Ok : q136xRead24.Valid 2 Sample.sinc :=
  ((Grid.certified512.sinc.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified1280.sinc.slice (i:=195) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead25 : Source := ⟨0x01f00000000000000000000000000000000f,0x0400007fd80436da00000000000000000400007ffff67f78,0x0400007fd80465f700000000000000000400007ffff6b0ba⟩
private theorem q136xRead25Ok : q136xRead25.Valid 2 Sample.th :=
  ((Grid.certified0.th.slice (i:=15) (m:=1) (by decide +kernel)).append (Grid.certified256.th.slice (i:=240) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q136xRead26 : Source := ⟨0x05c3000000000000000000000000000002e9,0x0400007ea26d25fa00000000000000000400007fa5f614f3,0x0400007ea26d530900000000000000000400007fa5f6439e⟩
private theorem q136xRead26Ok : q136xRead26.Valid 2 Sample.th :=
  ((Grid.certified512.th.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified1280.th.slice (i:=195) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
def q136xInput : Cubes := ⟨⟨⟨0x040000600000000000000000000000000400006000000000,true⟩,⟨0x040000c0000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x04000040a6aaaaaa0000000000000000040000014d555555,true⟩,⟨0x0400008000000000000000000000000004000040a6aaaaaa,true⟩⟩,⟨⟨0x0400000038c0b63900000000000000000400000038c0b639,true⟩,⟨0x040000869b21f2530000000000000000040000869b21f253,true⟩⟩⟩
def q136xContract : ContractData := ⟨⟨q136xRead2,q136xRead4⟩,⟨⟨0x04000000f0000000000000000000000004000000f0000000,true⟩,⟨q136xRead6,q136xRead8⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q136xRead10,q136xRead12⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558⟩,⟨q136xRead14,q136xRead16⟩,⟨⟨q136xRead17,⟨q136xRead18,q136xRead19⟩⟩,⟨q136xRead20,⟨q136xRead21,q136xRead22⟩⟩⟩,⟨q136xRead23,q136xRead24⟩,⟨q136xRead25,q136xRead26⟩,⟨⟨0x04000165b727db8d00000000000000000400014a398977c3,0x040021d5f934458000000000000000000400031eda959d55⟩,⟨0x040000b31c7023580000000000000000040000c2e528fcd8,0x0400015bd8c36d09000000000000000004000169cd835123⟩,⟨0x04000200000000000000000000000000040003f5b02fd8c6,0x040003f5b02fd8c700000000000000000400c49ba5e3864d⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x0400007fec00a31500000000000000000400005af803d82f,true⟩⟩⟩
theorem q136xContractValid : q136xContract.Valid 2 := ⟨⟨q136xRead2Ok,q136xRead4Ok⟩,⟨q136xRead6Ok,q136xRead8Ok⟩,⟨q136xRead10Ok,q136xRead12Ok⟩,⟨q136xRead14Ok,q136xRead16Ok⟩,⟨⟨q136xRead17Ok,⟨q136xRead18Ok,q136xRead19Ok⟩⟩,⟨q136xRead20Ok,⟨q136xRead21Ok,q136xRead22Ok⟩⟩⟩,⟨q136xRead23Ok,q136xRead24Ok⟩,⟨q136xRead25Ok,q136xRead26Ok⟩⟩
def q136xLeft : Cubes := ⟨⟨⟨0x040000600000000000000000000000000400006000000000,true⟩,⟨0x040000c0000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x04000040a6aaaaaa0000000000000000040000014d555555,true⟩,⟨0x0400008000000000000000000000000004000040a6aaaaaa,true⟩⟩,⟨⟨0x04000007a27c4c8800000000000000000400000038c0b639,true⟩,⟨0x0400003fe873cb9000000000000000000400004369f15446,true⟩⟩⟩
def q136xRight : Cubes := ⟨⟨⟨0x040000600000000000000000000000000400006000000000,true⟩,⟨0x040000c0000000000000000000000000040000c000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x04000040a6aaaaaa0000000000000000040000014d555555,true⟩,⟨0x0400008000000000000000000000000004000040a6aaaaaa,true⟩⟩,⟨⟨0x0400003fe873cb9000000000000000000400004369f15446,true⟩,⟨0x040000782e6b4a990000000000000000040000869b21f253,true⟩⟩⟩
theorem q136xCheck : q136xContract.branchTo 2 .small q136xInput .b ⟨0x0400004f2faaaaab00000000000000000400004f2faaaaaa,true⟩ ⟨0x04000031eb851eb800000000000000000400001b1d47ae14,true⟩ q136xLeft q136xRight = true := by decide +kernel
theorem q136xDone (hl : Solved p13 .small 81 2 q136xLeft) (hr : Solved p13 .small 81 2 q136xRight) : Solved p13 .small 82 2 q136xInput := q136xContractValid.branchTo q136xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall13
