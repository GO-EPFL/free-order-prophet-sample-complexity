import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q2xRead1 : Source := ((Grid.page6144.discount.slice 0 1).append 1 (Grid.page6656.discount.slice 256 1))
private theorem q2xRead1Ok : q2xRead1.Valid 2 Sample.v :=
  ((Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q2xRead2 : Source := ((Grid.page6656.discount.slice 256 1).append 1 (Grid.page7680.discount.slice 0 1))
private theorem q2xRead2Ok : q2xRead2.Valid 2 Sample.v :=
  ((Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q2xRead3 : Source := (Grid.page1024.discount.pull 2 0x1707f)
private theorem q2xRead3Ok : q2xRead3.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x1707f)
private def q2xRead4 : Source := (Grid.page1024.discount.pull 2 0x17280)
private theorem q2xRead4Ok : q2xRead4.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x17280)
private def q2xRead5 : Source := (Grid.page1024.discount.pull 2 0xe039)
private theorem q2xRead5Ok : q2xRead5.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0xe039)
private def q2xRead6 : Source := (Grid.page1024.discount.pull 2 0xe23a)
private theorem q2xRead6Ok : q2xRead6.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0xe23a)
private def q2xRead7 : Source := ((Grid.page1536.discount.slice 507 1).append 1 (Grid.page2560.discount.slice 251 1))
private theorem q2xRead7Ok : q2xRead7.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=507) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.slice (i:=251) (m:=1) (by decide +kernel)))
private def q2xRead8 : Source := ((Grid.page4096.discount.slice 10 1).append 1 (Grid.page4608.discount.slice 266 1))
private theorem q2xRead8Ok : q2xRead8.Valid 2 Sample.v :=
  ((Grid.verified4096.1.slice (i:=10) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=266) (m:=1) (by decide +kernel)))
private def q2xRead9 : Source := (Grid.aux2560.phi.pull 2 0x1eaf5)
private theorem q2xRead9Ok : q2xRead9.Valid 2 Sample.phi :=
  (Grid.certified2560.phi.short 2 0x1eaf5 (by decide +kernel))
private def q2xRead10 : Source := (Grid.aux2560.dphi.pull 2 0x1eaf5)
private theorem q2xRead10Ok : q2xRead10.Valid 2 Sample.dphi :=
  (Grid.certified2560.dphi.short 2 0x1eaf5 (by decide +kernel))
private def q2xRead11 : Source := (Grid.aux2560.dphi.pull 2 0x1ecf6)
private theorem q2xRead11Ok : q2xRead11.Valid 2 Sample.dphi :=
  (Grid.certified2560.dphi.short 2 0x1ecf6 (by decide +kernel))
private def q2xRead12 : Source := (Grid.aux4096.phi.pull 2 0x804)
private theorem q2xRead12Ok : q2xRead12.Valid 2 Sample.phi :=
  (Grid.certified4096.phi.short 2 0x804 (by decide +kernel))
private def q2xRead13 : Source := (Grid.aux4096.dphi.pull 2 0x804)
private theorem q2xRead13Ok : q2xRead13.Valid 2 Sample.dphi :=
  (Grid.certified4096.dphi.short 2 0x804 (by decide +kernel))
private def q2xRead14 : Source := (Grid.aux4096.dphi.pull 2 0xa05)
private theorem q2xRead14Ok : q2xRead14.Valid 2 Sample.dphi :=
  (Grid.certified4096.dphi.short 2 0xa05 (by decide +kernel))
private def q2xRead15 : Source := (Grid.aux2560.sinc.pull 2 0x1eaf5)
private theorem q2xRead15Ok : q2xRead15.Valid 2 Sample.sinc :=
  (Grid.certified2560.sinc.short 2 0x1eaf5 (by decide +kernel))
private def q2xRead16 : Source := (Grid.aux4096.sinc.pull 2 0xa05)
private theorem q2xRead16Ok : q2xRead16.Valid 2 Sample.sinc :=
  (Grid.certified4096.sinc.short 2 0xa05 (by decide +kernel))
private def q2xRead17 : Source := (Grid.aux2560.th.pull 2 0x1eaf5)
private theorem q2xRead17Ok : q2xRead17.Valid 2 Sample.th :=
  (Grid.certified2560.th.short 2 0x1eaf5 (by decide +kernel))
private def q2xRead18 : Source := (Grid.aux4096.th.pull 2 0xa05)
private theorem q2xRead18Ok : q2xRead18.Valid 2 Sample.th :=
  (Grid.certified4096.th.short 2 0xa05 (by decide +kernel))
def q2xInput : Cubes := ⟨⟨⟨0x040001b00000000000000000000000000400018000000000,true⟩,⟨0x040001e0000000000000000000000000040001b000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩⟩,⟨⟨0x0400016d4ad5555600000000000000000400016d4ad55556,true⟩,⟨0x040001da95aaaaac0000000000000000040001da95aaaaac,true⟩⟩,⟨⟨0x04000048b9cd6b7d000000000000000004000048b9cd6b7d,true⟩,⟨0x04000066467232c5000000000000000004000066467232c5,true⟩⟩⟩
def q2xContract : ContractData := ⟨⟨q2xRead1,q2xRead2⟩,⟨⟨0x0400004b80000000000000000000000004000047f0000000,true⟩,⟨q2xRead3,q2xRead4⟩⟩,⟨⟨0x040000470000000000000000000000000400004390000000,true⟩,⟨q2xRead5,q2xRead6⟩⟩,⟨0x040001da12f684c10000000000000000040001da12f684c1,0x040002155555555800000000000000000400021555555558⟩,⟨q2xRead7,q2xRead8⟩,⟨⟨q2xRead9,⟨q2xRead10,q2xRead11⟩⟩,⟨q2xRead12,⟨q2xRead13,q2xRead14⟩⟩⟩,⟨q2xRead15,q2xRead16⟩,⟨q2xRead17,q2xRead18⟩,⟨⟨0x0400011a1adeb453000000000000000004000127d49b3dfa,0x04000156e17a37750000000000000000040001957eb13389⟩,⟨0x040000abe3b72a2e00000000000000000400009aa21a9971,0x040000dee866362a0000000000000000040000cc89b5cf37⟩,⟨0x0400008a175e284c00000000000000000400008a175e284c,0x040000b368315c0c0000000000000000040000b368315c0c⟩,⟨0x040000d5a52e66340000000000000000040000e855b85d78,true⟩,⟨0x040000f1d311d3dd0000000000000000040000f1d311d3dd,true⟩⟩⟩
theorem q2xContractValid : q2xContract.Valid 2 := ⟨⟨q2xRead1Ok,q2xRead2Ok⟩,⟨q2xRead3Ok,q2xRead4Ok⟩,⟨q2xRead5Ok,q2xRead6Ok⟩,⟨q2xRead7Ok,q2xRead8Ok⟩,⟨⟨q2xRead9Ok,⟨q2xRead10Ok,q2xRead11Ok⟩⟩,⟨q2xRead12Ok,⟨q2xRead13Ok,q2xRead14Ok⟩⟩⟩,⟨q2xRead15Ok,q2xRead16Ok⟩,⟨q2xRead17Ok,q2xRead18Ok⟩⟩
def q2xLeft : Cubes := ⟨⟨⟨0x040001b00000000000000000000000000400018000000000,true⟩,⟨0x040001e0000000000000000000000000040001b000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩⟩,⟨⟨0x0400016d4ad5555600000000000000000400016d4ad55556,true⟩,⟨0x040001a3f04000010000000000000000040001a3f0400001,true⟩⟩,⟨⟨0x04000048b9cd6b7d000000000000000004000048b9cd6b7d,true⟩,⟨0x04000066467232c5000000000000000004000066467232c5,true⟩⟩⟩
def q2xRight : Cubes := ⟨⟨⟨0x040001b00000000000000000000000000400018000000000,true⟩,⟨0x040001e0000000000000000000000000040001b000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x0400008a3d70a3d600000000000000000400008a3d70a3d6,true⟩⟩,⟨⟨0x040001a3f04000010000000000000000040001a3f0400001,true⟩,⟨0x040001da95aaaaac0000000000000000040001da95aaaaac,true⟩⟩,⟨⟨0x04000048b9cd6b7d000000000000000004000048b9cd6b7d,true⟩,⟨0x04000066467232c5000000000000000004000066467232c5,true⟩⟩⟩
theorem q2xCheck : Quick.ContractData.branchTo q2xContract 2 .long q2xInput .k ⟨0x0400003af450ebd900000000000000000400003af450ebd9,true⟩ ⟨0x0400001ffffffffe00000000000000000400001ffffffffe,true⟩ q2xLeft q2xRight = true := by decide +kernel
theorem q2xDone (hl : Solved p13 .long 74 2 q2xLeft) (hr : Solved p13 .long 74 2 q2xRight) : Solved p13 .long 75 2 q2xInput := Quick.branchTo q2xContractValid q2xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13
