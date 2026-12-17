import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q203xRead1 : Source := ((Grid.page3072.discount.slice 0 1).append 1 (Grid.page6144.discount.slice 0 1))
private theorem q203xRead1Ok : q203xRead1.Valid 2 Sample.v :=
  ((Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q203xRead2 : Source := ((Grid.page3584.discount.slice 256 1).append 1 (Grid.page6656.discount.slice 256 1))
private theorem q203xRead2Ok : q203xRead2.Valid 2 Sample.v :=
  ((Grid.verified3584.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q203xRead3 : Source := ((Grid.page512.discount.slice 456 1).append 1 (Grid.page1536.discount.slice 100 1))
private theorem q203xRead3Ok : q203xRead3.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=456) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=100) (m:=1) (by decide +kernel)))
private def q203xRead4 : Source := ((Grid.page512.discount.slice 457 1).append 1 (Grid.page1536.discount.slice 101 1))
private theorem q203xRead4Ok : q203xRead4.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=457) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=101) (m:=1) (by decide +kernel)))
private def q203xRead5 : Source := ((Grid.page0.discount.slice 119 1).append 1 (Grid.page512.discount.slice 23 1))
private theorem q203xRead5Ok : q203xRead5.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=119) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=23) (m:=1) (by decide +kernel)))
private def q203xRead6 : Source := ((Grid.page0.discount.slice 120 1).append 1 (Grid.page512.discount.slice 24 1))
private theorem q203xRead6Ok : q203xRead6.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=120) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=24) (m:=1) (by decide +kernel)))
private def q203xRead7 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q203xRead7Ok : q203xRead7.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q203xRead8 : Source := ((Grid.aux3584.phi.slice 137 1).append 1 (Grid.aux6144.phi.slice 233 1))
private theorem q203xRead8Ok : q203xRead8.Valid 2 Sample.phi :=
  ((Grid.certified3584.phi.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified6144.phi.slice (i:=233) (m:=1) (by decide +kernel)))
private def q203xRead9 : Source := ((Grid.aux3584.dphi.slice 137 1).append 1 (Grid.aux6144.dphi.slice 233 1))
private theorem q203xRead9Ok : q203xRead9.Valid 2 Sample.dphi :=
  ((Grid.certified3584.dphi.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified6144.dphi.slice (i:=233) (m:=1) (by decide +kernel)))
private def q203xRead10 : Source := ((Grid.aux3584.dphi.slice 138 1).append 1 (Grid.aux6144.dphi.slice 234 1))
private theorem q203xRead10Ok : q203xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified3584.dphi.slice (i:=138) (m:=1) (by decide +kernel)).append (Grid.certified6144.dphi.slice (i:=234) (m:=1) (by decide +kernel)))
private def q203xRead11 : Source := ((Grid.aux3584.sinc.slice 137 1).append 1 (Grid.aux6144.sinc.slice 233 1))
private theorem q203xRead11Ok : q203xRead11.Valid 2 Sample.sinc :=
  ((Grid.certified3584.sinc.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified6144.sinc.slice (i:=233) (m:=1) (by decide +kernel)))
private def q203xRead12 : Source := ((Grid.aux3584.sinc.slice 138 1).append 1 (Grid.aux6144.sinc.slice 234 1))
private theorem q203xRead12Ok : q203xRead12.Valid 2 Sample.sinc :=
  ((Grid.certified3584.sinc.slice (i:=138) (m:=1) (by decide +kernel)).append (Grid.certified6144.sinc.slice (i:=234) (m:=1) (by decide +kernel)))
private def q203xRead13 : Source := ((Grid.aux3584.th.slice 137 1).append 1 (Grid.aux6144.th.slice 233 1))
private theorem q203xRead13Ok : q203xRead13.Valid 2 Sample.th :=
  ((Grid.certified3584.th.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified6144.th.slice (i:=233) (m:=1) (by decide +kernel)))
private def q203xRead14 : Source := ((Grid.aux3584.th.slice 138 1).append 1 (Grid.aux6144.th.slice 234 1))
private theorem q203xRead14Ok : q203xRead14.Valid 2 Sample.th :=
  ((Grid.certified3584.th.slice (i:=138) (m:=1) (by decide +kernel)).append (Grid.certified6144.th.slice (i:=234) (m:=1) (by decide +kernel)))
def q203xInput : Cubes := ⟨⟨⟨0x04000180000000000000000000000000040000c000000000,true⟩,⟨0x040001b0000000000000000000000000040000f000000000,true⟩⟩,⟨⟨0x040000999999999900000000000000000400009999999999,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040002b52b5555580000000000000000040001a440aaaaac,true⟩,⟨0x040002e84555555a0000000000000000040001d39aaaaaae,true⟩⟩,⟨⟨0x040000a06d9ccbf000000000000000000400005ff5a2fbb0,true⟩,⟨0x040000ae32aef44a00000000000000000400006306d98619,true⟩⟩⟩
def q203xContract : ContractData := ⟨⟨q203xRead1,q203xRead2⟩,⟨⟨0x040000664000000000000000000000000400003c80000000,true⟩,⟨q203xRead3,q203xRead4⟩⟩,⟨⟨0x040000217000000000000000000000000400000770000000,true⟩,⟨q203xRead5,q203xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040001aaaaaaaaad0000000000000000040001aaaaaaaaad⟩,⟨q203xRead7,q203xRead5⟩,⟨⟨q203xRead8,⟨q203xRead9,q203xRead10⟩⟩,⟨q203xRead8,⟨q203xRead9,q203xRead10⟩⟩⟩,⟨q203xRead11,q203xRead12⟩,⟨q203xRead13,q203xRead14⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c5,0x040000e33ef01d570000000000000000040000d86e9c6250⟩,⟨0x04000062a89701b50000000000000000040000a91467dbc7,0x0400005e8ba28d0c00000000000000000400009bf1bdedba⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040001109106f6ba0000000000000000040000e07166fdf3,true⟩⟩⟩
theorem q203xContractValid : q203xContract.Valid 2 := ⟨⟨q203xRead1Ok,q203xRead2Ok⟩,⟨q203xRead3Ok,q203xRead4Ok⟩,⟨q203xRead5Ok,q203xRead6Ok⟩,⟨q203xRead7Ok,q203xRead5Ok⟩,⟨⟨q203xRead8Ok,⟨q203xRead9Ok,q203xRead10Ok⟩⟩,⟨q203xRead8Ok,⟨q203xRead9Ok,q203xRead10Ok⟩⟩⟩,⟨q203xRead11Ok,q203xRead12Ok⟩,⟨q203xRead13Ok,q203xRead14Ok⟩⟩
theorem q203xCheck : Quick.ContractData.empty q203xContract 2 .long q203xInput = true := by decide +kernel
theorem q203xDone  : Solved p13 .long 80 2 q203xInput := Quick.empty q203xContractValid q203xCheck
end FreeOrder.FullInfo.Packed.GenLong13
