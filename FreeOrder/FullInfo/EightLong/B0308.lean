import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile65536
import FreeOrder.FullInfo.HighGrid.Tile69120
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q308xRead1 : Source := (Grid.page67584.discount.slice 0 1)
private theorem q308xRead1Ok : q308xRead1.Valid 1 Sample.v :=
  (Grid.verified67584.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q308xRead2 : Source := (Grid.page73728.discount.slice 0 1)
private theorem q308xRead2Ok : q308xRead2.Valid 1 Sample.v :=
  (Grid.verified73728.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q308xRead3 : Source := (Grid.page0.discount.slice 181 1)
private theorem q308xRead3Ok : q308xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=181) (m:=1) (by decide +kernel))
private def q308xRead4 : Source := (Grid.page0.discount.slice 182 1)
private theorem q308xRead4Ok : q308xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=182) (m:=1) (by decide +kernel))
private def q308xRead5 : Source := (Grid.page4096.discount.slice 500 1)
private theorem q308xRead5Ok : q308xRead5.Valid 1 Sample.v :=
  (Grid.verified4096.1.slice (i:=500) (m:=1) (by decide +kernel))
private def q308xRead6 : Source := (Grid.page4096.discount.slice 501 1)
private theorem q308xRead6Ok : q308xRead6.Valid 1 Sample.v :=
  (Grid.verified4096.1.slice (i:=501) (m:=1) (by decide +kernel))
private def q308xRead7 : Source := (Grid.page0.discount.slice 0 1)
private theorem q308xRead7Ok : q308xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q308xRead8 : Source := (Grid.page7680.discount.slice 425 1)
private theorem q308xRead8Ok : q308xRead8.Valid 1 Sample.v :=
  (Grid.verified7680.1.slice (i:=425) (m:=1) (by decide +kernel))
private def q308xRead9 : Source := (Grid.aux65536.phi.slice 86 1)
private theorem q308xRead9Ok : q308xRead9.Valid 1 Sample.phi :=
  (Grid.certified65536.phi.slice (i:=86) (m:=1) (by decide +kernel))
private def q308xRead10 : Source := (Grid.aux65536.dphi.slice 86 1)
private theorem q308xRead10Ok : q308xRead10.Valid 1 Sample.dphi :=
  (Grid.certified65536.dphi.slice (i:=86) (m:=1) (by decide +kernel))
private def q308xRead11 : Source := (Grid.aux65536.dphi.slice 87 1)
private theorem q308xRead11Ok : q308xRead11.Valid 1 Sample.dphi :=
  (Grid.certified65536.dphi.slice (i:=87) (m:=1) (by decide +kernel))
private def q308xRead12 : Source := (Grid.aux69120.phi.slice 12 1)
private theorem q308xRead12Ok : q308xRead12.Valid 1 Sample.phi :=
  (Grid.certified69120.phi.slice (i:=12) (m:=1) (by decide +kernel))
private def q308xRead13 : Source := (Grid.aux69120.dphi.slice 12 1)
private theorem q308xRead13Ok : q308xRead13.Valid 1 Sample.dphi :=
  (Grid.certified69120.dphi.slice (i:=12) (m:=1) (by decide +kernel))
private def q308xRead14 : Source := (Grid.aux69120.dphi.slice 13 1)
private theorem q308xRead14Ok : q308xRead14.Valid 1 Sample.dphi :=
  (Grid.certified69120.dphi.slice (i:=13) (m:=1) (by decide +kernel))
private def q308xRead15 : Source := (Grid.aux65536.sinc.slice 86 1)
private theorem q308xRead15Ok : q308xRead15.Valid 1 Sample.sinc :=
  (Grid.certified65536.sinc.slice (i:=86) (m:=1) (by decide +kernel))
private def q308xRead16 : Source := (Grid.aux69120.sinc.slice 13 1)
private theorem q308xRead16Ok : q308xRead16.Valid 1 Sample.sinc :=
  (Grid.certified69120.sinc.slice (i:=13) (m:=1) (by decide +kernel))
private def q308xRead17 : Source := (Grid.aux65536.th.slice 86 1)
private theorem q308xRead17Ok : q308xRead17.Valid 1 Sample.th :=
  (Grid.certified65536.th.slice (i:=86) (m:=1) (by decide +kernel))
private def q308xRead18 : Source := (Grid.aux69120.th.slice 13 1)
private theorem q308xRead18Ok : q308xRead18.Valid 1 Sample.th :=
  (Grid.certified69120.th.slice (i:=13) (m:=1) (by decide +kernel))
def q308xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x04000015c28f5c28,true⟩,⟨0x0400001b22d0e561,true⟩⟩,⟨⟨0x0400bc7c00000000,true⟩,⟨0x040177f800000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q308xContract : ContractData := ⟨⟨q308xRead1,q308xRead2⟩,⟨⟨0x0400000b50000000,true⟩,⟨q308xRead3,q308xRead4⟩⟩,⟨⟨0x0400011f40000000,true⟩,⟨q308xRead5,q308xRead6⟩⟩,⟨0x0400096f1826a3f7,0x04000bc3c3c3c449⟩,⟨q308xRead7,q308xRead8⟩,⟨⟨q308xRead9,⟨q308xRead10,q308xRead11⟩⟩,⟨q308xRead12,⟨q308xRead13,q308xRead14⟩⟩⟩,⟨q308xRead15,q308xRead16⟩,⟨q308xRead17,q308xRead18⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040004b78c1351e5,0x04000a560127b21f⟩,⟨0x040000014a0cca1b,0x040000015bb32d3a⟩,⟨0x0400000000000000,true⟩,⟨0x040003854000da1b,true⟩⟩⟩
theorem q308xContractValid : q308xContract.Valid 1 := ⟨⟨q308xRead1Ok,q308xRead2Ok⟩,⟨q308xRead3Ok,q308xRead4Ok⟩,⟨q308xRead5Ok,q308xRead6Ok⟩,⟨q308xRead7Ok,q308xRead8Ok⟩,⟨⟨q308xRead9Ok,⟨q308xRead10Ok,q308xRead11Ok⟩⟩,⟨q308xRead12Ok,⟨q308xRead13Ok,q308xRead14Ok⟩⟩⟩,⟨q308xRead15Ok,q308xRead16Ok⟩,⟨q308xRead17Ok,q308xRead18Ok⟩⟩
theorem q308xCheck : Wide.empty q308xContract 1 .long q308xInput = true := by decide +kernel
theorem q308xDone  : Solved pMidEight .long 1 1 q308xInput := Wide.empty_correct q308xContractValid q308xCheck
end FreeOrder.FullInfo.Packed.GenEightLong
