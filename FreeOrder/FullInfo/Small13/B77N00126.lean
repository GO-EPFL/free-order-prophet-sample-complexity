import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q30xRead1 : Source := ⟨0x0180,0x040000e91734fe52,0x040000e91735066c⟩
private theorem q30xRead1Ok : q30xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead2 : Source := ⟨0x018000000000000000000000000000000180,0x040000e91734fe520000000000000000040000e91734fe52,0x040000e91735066c0000000000000000040000e91735066c⟩
private theorem q30xRead2Ok : q30xRead2.Valid 2 Sample.v :=
  (q30xRead1Ok.append q30xRead1Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q30xRead3 : Source := ⟨0x0240,0x040000de6aa9d96b,0x040000de6aa9e4f1⟩
private theorem q30xRead3Ok : q30xRead3.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=64) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead4 : Source := ⟨0x024000000000000000000000000000000240,0x040000de6aa9d96b0000000000000000040000de6aa9d96b,0x040000de6aa9e4f10000000000000000040000de6aa9e4f1⟩
private theorem q30xRead4Ok : q30xRead4.Valid 2 Sample.v :=
  (q30xRead3Ok.append q30xRead3Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q30xRead5 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q30xRead5Ok : q30xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead6 : Source := ⟨0x0,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩
private theorem q30xRead6Ok : q30xRead6.Valid 2 Sample.v :=
  (q30xRead5Ok.append q30xRead5Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q30xRead7 : Source := ⟨0x01,0x040000fff0007ffc,0x040000fff0008001⟩
private theorem q30xRead7Ok : q30xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead8 : Source := ⟨0x0100000000000000000000000000000001,0x040000fff0007ffc0000000000000000040000fff0007ffc,0x040000fff00080010000000000000000040000fff0008001⟩
private theorem q30xRead8Ok : q30xRead8.Valid 2 Sample.v :=
  (q30xRead7Ok.append q30xRead7Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q30xRead9 : Source := ⟨0x0240,0x04000086378c0031,0x04000086378f03c8⟩
private theorem q30xRead9Ok : q30xRead9.Valid 1 Sample.phi :=
  (Grid.certified512.phi.slice (i:=64) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead10 : Source := ⟨0x024000000000000000000000000000000240,0x04000086378c0031000000000000000004000086378c0031,0x04000086378f03c8000000000000000004000086378f03c8⟩
private theorem q30xRead10Ok : q30xRead10.Valid 2 Sample.phi :=
  (q30xRead9Ok.append q30xRead9Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q30xRead11 : Source := ⟨0x0240,0x0400002dcc0ecdff,0x0400002dcc36a824⟩
private theorem q30xRead11Ok : q30xRead11.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=64) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead12 : Source := ⟨0x024000000000000000000000000000000240,0x0400002dcc0ecdff00000000000000000400002dcc0ecdff,0x0400002dcc36a82400000000000000000400002dcc36a824⟩
private theorem q30xRead12Ok : q30xRead12.Valid 2 Sample.dphi :=
  (q30xRead11Ok.append q30xRead11Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q30xRead13 : Source := ⟨0x0241,0x0400002dcd82676e,0x0400002dcdaa202b⟩
private theorem q30xRead13Ok : q30xRead13.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=65) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead14 : Source := ⟨0x024100000000000000000000000000000241,0x0400002dcd82676e00000000000000000400002dcd82676e,0x0400002dcdaa202b00000000000000000400002dcdaa202b⟩
private theorem q30xRead14Ok : q30xRead14.Valid 2 Sample.dphi :=
  (q30xRead13Ok.append q30xRead13Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q30xRead15 : Source := ⟨0x0240,0x040000eed09d3231,0x040000eed09d8424⟩
private theorem q30xRead15Ok : q30xRead15.Valid 1 Sample.sinc :=
  (Grid.certified512.sinc.slice (i:=64) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead16 : Source := ⟨0x024000000000000000000000000000000240,0x040000eed09d32310000000000000000040000eed09d3231,0x040000eed09d84240000000000000000040000eed09d8424⟩
private theorem q30xRead16Ok : q30xRead16.Valid 2 Sample.sinc :=
  (q30xRead15Ok.append q30xRead15Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q30xRead17 : Source := ⟨0x0241,0x040000eec953970b,0x040000eec953e8f6⟩
private theorem q30xRead17Ok : q30xRead17.Valid 1 Sample.sinc :=
  (Grid.certified512.sinc.slice (i:=65) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead18 : Source := ⟨0x024100000000000000000000000000000241,0x040000eec953970b0000000000000000040000eec953970b,0x040000eec953e8f60000000000000000040000eec953e8f6⟩
private theorem q30xRead18Ok : q30xRead18.Valid 2 Sample.sinc :=
  (q30xRead17Ok.append q30xRead17Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q30xRead19 : Source := ⟨0x0240,0x0400007fca1b27c2,0x0400007fca1b56b2⟩
private theorem q30xRead19Ok : q30xRead19.Valid 1 Sample.th :=
  (Grid.certified512.th.slice (i:=64) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead20 : Source := ⟨0x024000000000000000000000000000000240,0x0400007fca1b27c200000000000000000400007fca1b27c2,0x0400007fca1b56b200000000000000000400007fca1b56b2⟩
private theorem q30xRead20Ok : q30xRead20.Valid 2 Sample.th :=
  (q30xRead19Ok.append q30xRead19Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q30xRead21 : Source := ⟨0x0241,0x0400007fc9eb4dae,0x0400007fc9eb7c9b⟩
private theorem q30xRead21Ok : q30xRead21.Valid 1 Sample.th :=
  (Grid.certified512.th.slice (i:=65) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q30xRead22 : Source := ⟨0x024100000000000000000000000000000241,0x0400007fc9eb4dae00000000000000000400007fc9eb4dae,0x0400007fc9eb7c9b00000000000000000400007fc9eb7c9b⟩
private theorem q30xRead22Ok : q30xRead22.Valid 2 Sample.th :=
  (q30xRead21Ok.append q30xRead21Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
def q30xInput : Cubes := ⟨⟨⟨0x040000180000000000000000000000000400001800000000,true⟩,⟨0x040000240000000000000000000000000400002400000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400009999999999,true⟩,⟨0x04000099999999990000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000520000000000000000000000000400004000000000,true⟩,⟨0x040000640000000100000000000000000400005000000001,true⟩⟩,⟨⟨0x040000112f42139b000000000000000004000010be75e60f,true⟩,⟨0x0400001914bbfb1800000000000000000400001981425f27,true⟩⟩⟩
def q30xContract : ContractData := ⟨⟨q30xRead2,q30xRead4⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q30xRead6,q30xRead8⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q30xRead6,q30xRead8⟩⟩,⟨0x040001aaaaaaaaac0000000000000000040001638e38e38d,0x04000215555555580000000000000000040001aaaaaaaaad⟩,⟨q30xRead6,q30xRead6⟩,⟨⟨q30xRead10,⟨q30xRead12,q30xRead14⟩⟩,⟨q30xRead10,⟨q30xRead12,q30xRead14⟩⟩⟩,⟨q30xRead16,q30xRead18⟩,⟨q30xRead20,q30xRead22⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000d5555555540000000000000000040000b1c71c71c5,0x0400010aaaaaaaac0000000000000000040000d555555556⟩,⟨0x04000369d0369cf700000000000000000400044444444432,0x0400031f3831f38400000000000000000400040000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000665d9ec50f00000000000000000400005a6f69bce2,true⟩⟩⟩
theorem q30xContractValid : q30xContract.Valid 2 := ⟨⟨q30xRead2Ok,q30xRead4Ok⟩,⟨q30xRead6Ok,q30xRead8Ok⟩,⟨q30xRead6Ok,q30xRead8Ok⟩,⟨q30xRead6Ok,q30xRead6Ok⟩,⟨⟨q30xRead10Ok,⟨q30xRead12Ok,q30xRead14Ok⟩⟩,⟨q30xRead10Ok,⟨q30xRead12Ok,q30xRead14Ok⟩⟩⟩,⟨q30xRead16Ok,q30xRead18Ok⟩,⟨q30xRead20Ok,q30xRead22Ok⟩⟩
theorem q30xCheck : q30xContract.empty 2 .small q30xInput = true := by decide +kernel
theorem q30xDone  : Solved p13 .small 77 2 q30xInput := q30xContractValid.empty q30xCheck
end FreeOrder.FullInfo.Packed.GenSmall13
