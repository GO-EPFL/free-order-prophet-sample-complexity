import FreeOrder.FullInfo.AuxGrid.Page16
import FreeOrder.FullInfo.AuxGrid.Page37
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page27
import FreeOrder.FullInfo.PriceGrid.Page28
import FreeOrder.FullInfo.PriceGrid.Page38
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page46
import FreeOrder.FullInfo.PriceGrid.Page47
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q156xRead1 : Source := ((Grid.page95232.discount.slice 0 1).append 1 (Grid.page96768.discount.slice 0 1))
private theorem q156xRead1Ok : q156xRead1.Valid 2 Sample.v :=
  ((Grid.verified95232.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified96768.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q156xRead2 : Source := ((Grid.page96768.discount.slice 0 1).append 1 (Grid.page98304.discount.slice 0 1))
private theorem q156xRead2Ok : q156xRead2.Valid 2 Sample.v :=
  ((Grid.verified96768.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified98304.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q156xRead3 : Source := (Grid.page1536.discount.pull 2 0x2a954)
private theorem q156xRead3Ok : q156xRead3.Valid 2 Sample.v :=
  (Grid.verified1536.1.pullFull 2 0x2a954)
private def q156xRead4 : Source := (Grid.page1536.discount.pull 2 0x2ab55)
private theorem q156xRead4Ok : q156xRead4.Valid 2 Sample.v :=
  (Grid.verified1536.1.pullFull 2 0x2ab55)
private def q156xRead5 : Source := (Grid.page512.discount.pull 2 0x140a0)
private theorem q156xRead5Ok : q156xRead5.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x140a0)
private def q156xRead6 : Source := (Grid.page512.discount.pull 2 0x142a1)
private theorem q156xRead6Ok : q156xRead6.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x142a1)
private def q156xRead7 : Source := ((Grid.page56320.discount.slice 88 1).append 1 (Grid.page57856.discount.slice 88 1))
private theorem q156xRead7Ok : q156xRead7.Valid 2 Sample.v :=
  ((Grid.verified56320.1.slice (i:=88) (m:=1) (by decide +kernel)).append (Grid.verified57856.1.slice (i:=88) (m:=1) (by decide +kernel)))
private def q156xRead8 : Source := ((Grid.page79360.discount.slice 2 1).append 1 (Grid.page80896.discount.slice 2 1))
private theorem q156xRead8Ok : q156xRead8.Valid 2 Sample.v :=
  ((Grid.verified79360.1.slice (i:=2) (m:=1) (by decide +kernel)).append (Grid.verified80896.1.slice (i:=2) (m:=1) (by decide +kernel)))
private def q156xRead9 : Source := (Grid.aux17152.phi.pull 2 0x1fafd)
private theorem q156xRead9Ok : q156xRead9.Valid 2 Sample.phi :=
  (Grid.certified17152.phi.short 2 0x1fafd (by decide +kernel))
private def q156xRead10 : Source := (Grid.aux17152.dphi.pull 2 0x1fafd)
private theorem q156xRead10Ok : q156xRead10.Valid 2 Sample.dphi :=
  (Grid.certified17152.dphi.short 2 0x1fafd (by decide +kernel))
private def q156xRead11 : Source := (Grid.aux17152.dphi.pull 2 0x1fcfe)
private theorem q156xRead11Ok : q156xRead11.Valid 2 Sample.dphi :=
  (Grid.certified17152.dphi.short 2 0x1fcfe (by decide +kernel))
private def q156xRead12 : Source := (Grid.aux38656.phi.pull 2 0x14ea7)
private theorem q156xRead12Ok : q156xRead12.Valid 2 Sample.phi :=
  (Grid.certified38656.phi.short 2 0x14ea7 (by decide +kernel))
private def q156xRead13 : Source := (Grid.aux38656.dphi.pull 2 0x14ea7)
private theorem q156xRead13Ok : q156xRead13.Valid 2 Sample.dphi :=
  (Grid.certified38656.dphi.short 2 0x14ea7 (by decide +kernel))
private def q156xRead14 : Source := (Grid.aux38656.dphi.pull 2 0x150a8)
private theorem q156xRead14Ok : q156xRead14.Valid 2 Sample.dphi :=
  (Grid.certified38656.dphi.short 2 0x150a8 (by decide +kernel))
private def q156xRead15 : Source := (Grid.aux17152.sinc.pull 2 0x1fafd)
private theorem q156xRead15Ok : q156xRead15.Valid 2 Sample.sinc :=
  (Grid.certified17152.sinc.short 2 0x1fafd (by decide +kernel))
private def q156xRead16 : Source := (Grid.aux38656.sinc.pull 2 0x150a8)
private theorem q156xRead16Ok : q156xRead16.Valid 2 Sample.sinc :=
  (Grid.certified38656.sinc.short 2 0x150a8 (by decide +kernel))
private def q156xRead17 : Source := (Grid.aux17152.th.pull 2 0x1fafd)
private theorem q156xRead17Ok : q156xRead17.Valid 2 Sample.th :=
  (Grid.certified17152.th.short 2 0x1fafd (by decide +kernel))
private def q156xRead18 : Source := (Grid.aux38656.th.pull 2 0x150a8)
private theorem q156xRead18Ok : q156xRead18.Valid 2 Sample.th :=
  (Grid.certified38656.th.short 2 0x150a8 (by decide +kernel))
def q156xInput : Cubes := ⟨⟨⟨0x040017a00000000000000000000000000400174000000000,true⟩,⟨0x04001800000000000000000000000000040017a000000000,true⟩⟩,⟨⟨0x040000999999999900000000000000000400009999999999,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040007151000000800000000000000000400071510000008,true⟩,⟨0x04000d2a20000010000000000000000004000d2a20000010,true⟩⟩,⟨⟨0x040000800000000500000000000000000400008000000005,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q156xContract : ContractData := ⟨⟨q156xRead1,q156xRead2⟩,⟨⟨0x040000754000000000000000000000000400007540000000,true⟩,⟨q156xRead3,q156xRead4⟩⟩,⟨⟨0x0400002a0000000000000000000000000400002a00000000,true⟩,⟨q156xRead5,q156xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040001aaaaaaaaad0000000000000000040001aaaaaaaaad⟩,⟨q156xRead7,q156xRead8⟩,⟨⟨q156xRead9,⟨q156xRead10,q156xRead11⟩⟩,⟨q156xRead12,⟨q156xRead13,q156xRead14⟩⟩⟩,⟨q156xRead15,q156xRead16⟩,⟨q156xRead17,q156xRead18⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000200000000000000000400010000000003⟩,⟨0x040000d9cdd1284a0000000000000000040000d9cdcc7e36,0x040001055d6da53f0000000000000000040001055d6d9ff9⟩,⟨0x040000137237bc9f0000000000000000040000137237bc9f,0x040000242585f3ce0000000000000000040000242585f3ce⟩,⟨0x040000a1e89b12430000000000000000040000a1e89b1244,true⟩,⟨0x040001bc352da5020000000000000000040001bc352da502,true⟩⟩⟩
theorem q156xContractValid : q156xContract.Valid 2 := ⟨⟨q156xRead1Ok,q156xRead2Ok⟩,⟨q156xRead3Ok,q156xRead4Ok⟩,⟨q156xRead5Ok,q156xRead6Ok⟩,⟨q156xRead7Ok,q156xRead8Ok⟩,⟨⟨q156xRead9Ok,⟨q156xRead10Ok,q156xRead11Ok⟩⟩,⟨q156xRead12Ok,⟨q156xRead13Ok,q156xRead14Ok⟩⟩⟩,⟨q156xRead15Ok,q156xRead16Ok⟩,⟨q156xRead17Ok,q156xRead18Ok⟩⟩
def q156xLeft : Cubes := ⟨⟨⟨0x040017a00000000000000000000000000400174000000000,true⟩,⟨0x04001800000000000000000000000000040017a000000000,true⟩⟩,⟨⟨0x040000999999999900000000000000000400009999999999,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040007151000000800000000000000000400071510000008,true⟩,⟨0x04000d2a20000010000000000000000004000d2a20000010,true⟩⟩,⟨⟨0x04000082aeb0c30b000000000000000004000082aeadfe93,true⟩,⟨0x040000c1575861850000000000000000040000c15756ff49,true⟩⟩⟩
def q156xRight : Cubes := ⟨⟨⟨0x040017a00000000000000000000000000400174000000000,true⟩,⟨0x04001800000000000000000000000000040017a000000000,true⟩⟩,⟨⟨0x040000999999999900000000000000000400009999999999,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040007151000000800000000000000000400071510000008,true⟩,⟨0x04000d2a20000010000000000000000004000d2a20000010,true⟩⟩,⟨⟨0x040000c1575861850000000000000000040000c15756ff49,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
theorem q156xCheck : Quick.ContractData.branchTo q156xContract 2 .long q156xInput .b ⟨0x0400007646e421b000000000000000000400007646e421b0,true⟩ ⟨0x040000333333333400000000000000000400003333333334,true⟩ q156xLeft q156xRight = true := by decide +kernel
theorem q156xDone (hl : Solved p13 .long 78 2 q156xLeft) (hr : Solved p13 .long 78 2 q156xRight) : Solved p13 .long 79 2 q156xInput := Quick.branchTo q156xContractValid q156xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13
