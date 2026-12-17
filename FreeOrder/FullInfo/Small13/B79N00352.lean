import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q81xRead1 : Source := ⟨0x0300,0x040000d43b409194,0x040000d43b40a033⟩
private theorem q81xRead1Ok : q81xRead1.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead2 : Source := ⟨0x030000000000000000000000000000000300,0x040000d43b4091940000000000000000040000d43b409194,0x040000d43b40a0330000000000000000040000d43b40a033⟩
private theorem q81xRead2Ok : q81xRead2.Valid 2 Sample.v :=
  (q81xRead1Ok.append q81xRead1Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q81xRead3 : Source := ⟨0x0480,0x040000c13d2b0648,0x040000c13d2b1a27⟩
private theorem q81xRead3Ok : q81xRead3.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead4 : Source := ⟨0x048000000000000000000000000000000480,0x040000c13d2b06480000000000000000040000c13d2b0648,0x040000c13d2b1a270000000000000000040000c13d2b1a27⟩
private theorem q81xRead4Ok : q81xRead4.Valid 2 Sample.v :=
  (q81xRead3Ok.append q81xRead3Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q81xRead5 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q81xRead5Ok : q81xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead6 : Source := ⟨0x0,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩
private theorem q81xRead6Ok : q81xRead6.Valid 2 Sample.v :=
  (q81xRead5Ok.append q81xRead5Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q81xRead7 : Source := ⟨0x01,0x040000fff0007ffc,0x040000fff0008001⟩
private theorem q81xRead7Ok : q81xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead8 : Source := ⟨0x0100000000000000000000000000000001,0x040000fff0007ffc0000000000000000040000fff0007ffc,0x040000fff00080010000000000000000040000fff0008001⟩
private theorem q81xRead8Ok : q81xRead8.Valid 2 Sample.v :=
  (q81xRead7Ok.append q81xRead7Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q81xRead9 : Source := ⟨0x0480,0x0400008ce4bd1146,0x0400008ce4beca16⟩
private theorem q81xRead9Ok : q81xRead9.Valid 1 Sample.phi :=
  (Grid.certified1024.phi.slice (i:=128) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead10 : Source := ⟨0x048000000000000000000000000000000480,0x0400008ce4bd114600000000000000000400008ce4bd1146,0x0400008ce4beca1600000000000000000400008ce4beca16⟩
private theorem q81xRead10Ok : q81xRead10.Valid 2 Sample.phi :=
  (q81xRead9Ok.append q81xRead9Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q81xRead11 : Source := ⟨0x0480,0x0400003134c765ea,0x0400003134d1ebc8⟩
private theorem q81xRead11Ok : q81xRead11.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=128) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead12 : Source := ⟨0x048000000000000000000000000000000480,0x0400003134c765ea00000000000000000400003134c765ea,0x0400003134d1ebc800000000000000000400003134d1ebc8⟩
private theorem q81xRead12Ok : q81xRead12.Valid 2 Sample.dphi :=
  (q81xRead11Ok.append q81xRead11Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q81xRead13 : Source := ⟨0x0481,0x04000031365c25ec,0x040000313666a766⟩
private theorem q81xRead13Ok : q81xRead13.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=129) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead14 : Source := ⟨0x048100000000000000000000000000000481,0x04000031365c25ec000000000000000004000031365c25ec,0x040000313666a7660000000000000000040000313666a766⟩
private theorem q81xRead14Ok : q81xRead14.Valid 2 Sample.dphi :=
  (q81xRead13Ok.append q81xRead13Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q81xRead15 : Source := ⟨0x0480,0x040000df2683313c,0x040000df268377e4⟩
private theorem q81xRead15Ok : q81xRead15.Valid 1 Sample.sinc :=
  (Grid.certified1024.sinc.slice (i:=128) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead16 : Source := ⟨0x048000000000000000000000000000000480,0x040000df2683313c0000000000000000040000df2683313c,0x040000df268377e40000000000000000040000df268377e4⟩
private theorem q81xRead16Ok : q81xRead16.Valid 2 Sample.sinc :=
  (q81xRead15Ok.append q81xRead15Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q81xRead17 : Source := ⟨0x0481,0x040000df1fddb1ff,0x040000df1fddf8a2⟩
private theorem q81xRead17Ok : q81xRead17.Valid 1 Sample.sinc :=
  (Grid.certified1024.sinc.slice (i:=129) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead18 : Source := ⟨0x048100000000000000000000000000000481,0x040000df1fddb1ff0000000000000000040000df1fddb1ff,0x040000df1fddf8a20000000000000000040000df1fddf8a2⟩
private theorem q81xRead18Ok : q81xRead18.Valid 2 Sample.sinc :=
  (q81xRead17Ok.append q81xRead17Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q81xRead19 : Source := ⟨0x0480,0x0400007f29b1cd2e,0x0400007f29b1fb13⟩
private theorem q81xRead19Ok : q81xRead19.Valid 1 Sample.th :=
  (Grid.certified1024.th.slice (i:=128) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead20 : Source := ⟨0x048000000000000000000000000000000480,0x0400007f29b1cd2e00000000000000000400007f29b1cd2e,0x0400007f29b1fb1300000000000000000400007f29b1fb13⟩
private theorem q81xRead20Ok : q81xRead20.Valid 2 Sample.th :=
  (q81xRead19Ok.append q81xRead19Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q81xRead21 : Source := ⟨0x0481,0x0400007f29534332,0x0400007f29537116⟩
private theorem q81xRead21Ok : q81xRead21.Valid 1 Sample.th :=
  (Grid.certified1024.th.slice (i:=129) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q81xRead22 : Source := ⟨0x048100000000000000000000000000000481,0x0400007f2953433200000000000000000400007f29534332,0x0400007f2953711600000000000000000400007f29537116⟩
private theorem q81xRead22Ok : q81xRead22.Valid 2 Sample.th :=
  (q81xRead21Ok.append q81xRead21Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
def q81xInput : Cubes := ⟨⟨⟨0x040000300000000000000000000000000400003000000000,true⟩,⟨0x040000480000000000000000000000000400004800000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400009999999999,true⟩,⟨0x04000099999999990000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000a40000000000000000000000000400008000000000,true⟩,⟨0x040000c8000000010000000000000000040000a000000001,true⟩⟩,⟨⟨0x0400001e0d2d546c00000000000000000400001d3dd4fe5b,true⟩,⟨0x0400002c7319dc0700000000000000000400002d3e2ff843,true⟩⟩⟩
def q81xContract : ContractData := ⟨⟨q81xRead2,q81xRead4⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q81xRead6,q81xRead8⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q81xRead6,q81xRead8⟩⟩,⟨0x040001aaaaaaaaac0000000000000000040001638e38e38d,0x04000215555555580000000000000000040001aaaaaaaaad⟩,⟨q81xRead6,q81xRead6⟩,⟨⟨q81xRead10,⟨q81xRead12,q81xRead14⟩⟩,⟨q81xRead10,⟨q81xRead12,q81xRead14⟩⟩⟩,⟨q81xRead16,q81xRead18⟩,⟨q81xRead20,q81xRead22⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000d5555555540000000000000000040000b1c71c71c5,0x0400010aaaaaaaac0000000000000000040000d555555556⟩,⟨0x040001b4e81b4e7e0000000000000000040002222222221d,0x0400018f9c18f9c200000000000000000400020000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x04000090695ecc6500000000000000000400007f94abfe34,true⟩⟩⟩
theorem q81xContractValid : q81xContract.Valid 2 := ⟨⟨q81xRead2Ok,q81xRead4Ok⟩,⟨q81xRead6Ok,q81xRead8Ok⟩,⟨q81xRead6Ok,q81xRead8Ok⟩,⟨q81xRead6Ok,q81xRead6Ok⟩,⟨⟨q81xRead10Ok,⟨q81xRead12Ok,q81xRead14Ok⟩⟩,⟨q81xRead10Ok,⟨q81xRead12Ok,q81xRead14Ok⟩⟩⟩,⟨q81xRead16Ok,q81xRead18Ok⟩,⟨q81xRead20Ok,q81xRead22Ok⟩⟩
theorem q81xCheck : q81xContract.empty 2 .small q81xInput = true := by decide +kernel
theorem q81xDone  : Solved p13 .small 79 2 q81xInput := q81xContractValid.empty q81xCheck
end FreeOrder.FullInfo.Packed.GenSmall13
