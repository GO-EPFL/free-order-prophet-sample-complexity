import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q8xRead1 : Source := (Grid.page5120.discount.slice 256 1)
private theorem q8xRead1Ok : q8xRead1.Valid 1 Sample.v :=
  (Grid.verified5120.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q8xRead2 : Source := (Grid.page5632.discount.slice 128 1)
private theorem q8xRead2Ok : q8xRead2.Valid 1 Sample.v :=
  (Grid.verified5632.1.slice (i:=128) (m:=1) (by decide +kernel))
private def q8xRead3 : Source := (Grid.page512.discount.slice 16 1)
private theorem q8xRead3Ok : q8xRead3.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=16) (m:=1) (by decide +kernel))
private def q8xRead4 : Source := (Grid.page512.discount.slice 17 1)
private theorem q8xRead4Ok : q8xRead4.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=17) (m:=1) (by decide +kernel))
private def q8xRead5 : Source := (Grid.page1536.discount.slice 43 1)
private theorem q8xRead5Ok : q8xRead5.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=43) (m:=1) (by decide +kernel))
private def q8xRead6 : Source := (Grid.page1536.discount.slice 44 1)
private theorem q8xRead6Ok : q8xRead6.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=44) (m:=1) (by decide +kernel))
private def q8xRead7 : Source := (Grid.page4096.discount.slice 231 1)
private theorem q8xRead7Ok : q8xRead7.Valid 1 Sample.v :=
  (Grid.verified4096.1.slice (i:=231) (m:=1) (by decide +kernel))
private def q8xRead8 : Source := (Grid.page4608.discount.slice 486 1)
private theorem q8xRead8Ok : q8xRead8.Valid 1 Sample.v :=
  (Grid.verified4608.1.slice (i:=486) (m:=1) (by decide +kernel))
private def q8xRead9 : Source := (Grid.aux512.phi.slice 153 1)
private theorem q8xRead9Ok : q8xRead9.Valid 1 Sample.phi :=
  (Grid.certified512.phi.slice (i:=153) (m:=1) (by decide +kernel))
private def q8xRead10 : Source := (Grid.aux512.dphi.slice 153 1)
private theorem q8xRead10Ok : q8xRead10.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=153) (m:=1) (by decide +kernel))
private def q8xRead11 : Source := (Grid.aux512.dphi.slice 154 1)
private theorem q8xRead11Ok : q8xRead11.Valid 1 Sample.dphi :=
  (Grid.certified512.dphi.slice (i:=154) (m:=1) (by decide +kernel))
private def q8xRead12 : Source := (Grid.aux1024.phi.slice 24 1)
private theorem q8xRead12Ok : q8xRead12.Valid 1 Sample.phi :=
  (Grid.certified1024.phi.slice (i:=24) (m:=1) (by decide +kernel))
private def q8xRead13 : Source := (Grid.aux1024.dphi.slice 24 1)
private theorem q8xRead13Ok : q8xRead13.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=24) (m:=1) (by decide +kernel))
private def q8xRead14 : Source := (Grid.aux1024.dphi.slice 25 1)
private theorem q8xRead14Ok : q8xRead14.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=25) (m:=1) (by decide +kernel))
private def q8xRead15 : Source := (Grid.aux512.sinc.slice 153 1)
private theorem q8xRead15Ok : q8xRead15.Valid 1 Sample.sinc :=
  (Grid.certified512.sinc.slice (i:=153) (m:=1) (by decide +kernel))
private def q8xRead16 : Source := (Grid.aux1024.sinc.slice 25 1)
private theorem q8xRead16Ok : q8xRead16.Valid 1 Sample.sinc :=
  (Grid.certified1024.sinc.slice (i:=25) (m:=1) (by decide +kernel))
private def q8xRead17 : Source := (Grid.aux512.th.slice 153 1)
private theorem q8xRead17Ok : q8xRead17.Valid 1 Sample.th :=
  (Grid.certified512.th.slice (i:=153) (m:=1) (by decide +kernel))
private def q8xRead18 : Source := (Grid.aux1024.th.slice 25 1)
private theorem q8xRead18Ok : q8xRead18.Valid 1 Sample.th :=
  (Grid.certified1024.th.slice (i:=25) (m:=1) (by decide +kernel))
def q8xInput : Cubes := ⟨⟨⟨0x0400015000000000,true⟩,⟨0x0400016800000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x04000063d70a3d70,true⟩⟩,⟨⟨0x0400008a9caaaaaa,true⟩,⟨0x040000a7f57fffff,true⟩⟩,⟨⟨0x0400005d18dd8d64,true⟩,⟨0x040000729e084614,true⟩⟩⟩
def q8xContract : ContractData := ⟨⟨q8xRead1,q8xRead2⟩,⟨⟨0x0400002100000000,true⟩,⟨q8xRead3,q8xRead4⟩⟩,⟨⟨0x04000062b0000000,true⟩,⟨q8xRead5,q8xRead6⟩⟩,⟨0x040002906906906d,0x040003555555555f⟩,⟨q8xRead7,q8xRead8⟩,⟨⟨q8xRead9,⟨q8xRead10,q8xRead11⟩⟩,⟨q8xRead12,⟨q8xRead13,q8xRead14⟩⟩⟩,⟨q8xRead15,q8xRead16⟩,⟨q8xRead17,q8xRead18⟩,⟨⟨0x0400011734286f60,0x040001233045a160⟩,⟨0x040001016718eb3b,0x0400015e09b4cadd⟩,⟨0x0400018630c49263,0x040001d8cd45f49d⟩,⟨0x040000e46e7c8d13,true⟩,⟨0x0400009276bd063e,true⟩⟩⟩
theorem q8xContractValid : q8xContract.Valid 1 := ⟨⟨q8xRead1Ok,q8xRead2Ok⟩,⟨q8xRead3Ok,q8xRead4Ok⟩,⟨q8xRead5Ok,q8xRead6Ok⟩,⟨q8xRead7Ok,q8xRead8Ok⟩,⟨⟨q8xRead9Ok,⟨q8xRead10Ok,q8xRead11Ok⟩⟩,⟨q8xRead12Ok,⟨q8xRead13Ok,q8xRead14Ok⟩⟩⟩,⟨q8xRead15Ok,q8xRead16Ok⟩,⟨q8xRead17Ok,q8xRead18Ok⟩⟩
def q8xLeft : Cubes := ⟨⟨⟨0x0400015000000000,true⟩,⟨0x0400016800000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x04000063d70a3d70,true⟩⟩,⟨⟨0x0400008a9caaaaaa,true⟩,⟨0x0400009949155554,true⟩⟩,⟨⟨0x0400005d18dd8d64,true⟩,⟨0x040000729e084614,true⟩⟩⟩
def q8xRight : Cubes := ⟨⟨⟨0x0400015000000000,true⟩,⟨0x0400016800000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x04000063d70a3d70,true⟩⟩,⟨⟨0x0400009949155554,true⟩,⟨0x040000a7f57fffff,true⟩⟩,⟨⟨0x0400005d18dd8d64,true⟩,⟨0x040000729e084614,true⟩⟩⟩
theorem q8xCheck : q8xContract.branchTo 1 .small q8xInput .k ⟨0x04000024af0aaaaa,true⟩ ⟨0x04000015f4881062,true⟩ q8xLeft q8xRight = true := by decide +kernel
theorem q8xDone (hl : Solved p12 .small 74 1 q8xLeft) (hr : Solved p12 .small 74 1 q8xRight) : Solved p12 .small 75 1 q8xInput := q8xContractValid.branchTo q8xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall12
