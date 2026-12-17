import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile64512
import FreeOrder.FullInfo.HighGrid.Tile67584
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q669xRead1 : Source := ((Grid.page73728.discount.slice 0 1).append 1 (Grid.page67584.discount.slice 0 1))
private theorem q669xRead1Ok : q669xRead1.Valid 2 Sample.v :=
  ((Grid.verified73728.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified67584.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q669xRead2 : Source := ((Grid.page79872.discount.slice 0 1).append 1 (Grid.page73728.discount.slice 0 1))
private theorem q669xRead2Ok : q669xRead2.Valid 2 Sample.v :=
  ((Grid.verified79872.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified73728.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q669xRead3 : Source := (Grid.page0.discount.pull 2 0xae57)
private theorem q669xRead3Ok : q669xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xae57)
private def q669xRead4 : Source := (Grid.page0.discount.pull 2 0xb058)
private theorem q669xRead4Ok : q669xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xb058)
private def q669xRead5 : Source := (Grid.page5632.discount.pull 2 0x26934)
private theorem q669xRead5Ok : q669xRead5.Valid 2 Sample.v :=
  (Grid.verified5632.1.pullFull 2 0x26934)
private def q669xRead6 : Source := (Grid.page5632.discount.pull 2 0x26b35)
private theorem q669xRead6Ok : q669xRead6.Valid 2 Sample.v :=
  (Grid.verified5632.1.pullFull 2 0x26b35)
private def q669xRead7 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q669xRead7Ok : q669xRead7.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q669xRead8 : Source := ((Grid.page14848.discount.slice 345 1).append 1 (Grid.page8704.discount.slice 345 1))
private theorem q669xRead8Ok : q669xRead8.Valid 2 Sample.v :=
  ((Grid.verified14848.1.slice (i:=345) (m:=1) (by decide +kernel)).append (Grid.verified8704.1.slice (i:=345) (m:=1) (by decide +kernel)))
private def q669xRead9 : Source := (Grid.aux64512.phi.pull 2 0x14ca6)
private theorem q669xRead9Ok : q669xRead9.Valid 2 Sample.phi :=
  (Grid.certified64512.phi.short 2 0x14ca6 (by decide +kernel))
private def q669xRead10 : Source := (Grid.aux64512.dphi.pull 2 0x14ca6)
private theorem q669xRead10Ok : q669xRead10.Valid 2 Sample.dphi :=
  (Grid.certified64512.dphi.short 2 0x14ca6 (by decide +kernel))
private def q669xRead11 : Source := (Grid.aux64512.dphi.pull 2 0x14ea7)
private theorem q669xRead11Ok : q669xRead11.Valid 2 Sample.dphi :=
  (Grid.certified64512.dphi.short 2 0x14ea7 (by decide +kernel))
private def q669xRead12 : Source := ((Grid.aux73728.phi.slice 204 1).append 1 (Grid.aux67584.phi.slice 204 1))
private theorem q669xRead12Ok : q669xRead12.Valid 2 Sample.phi :=
  ((Grid.certified73728.phi.slice (i:=204) (m:=1) (by decide +kernel)).append (Grid.certified67584.phi.slice (i:=204) (m:=1) (by decide +kernel)))
private def q669xRead13 : Source := ((Grid.aux73728.dphi.slice 204 1).append 1 (Grid.aux67584.dphi.slice 204 1))
private theorem q669xRead13Ok : q669xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified73728.dphi.slice (i:=204) (m:=1) (by decide +kernel)).append (Grid.certified67584.dphi.slice (i:=204) (m:=1) (by decide +kernel)))
private def q669xRead14 : Source := ((Grid.aux73728.dphi.slice 205 1).append 1 (Grid.aux67584.dphi.slice 205 1))
private theorem q669xRead14Ok : q669xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified73728.dphi.slice (i:=205) (m:=1) (by decide +kernel)).append (Grid.certified67584.dphi.slice (i:=205) (m:=1) (by decide +kernel)))
private def q669xRead15 : Source := (Grid.aux64512.sinc.pull 2 0x14ca6)
private theorem q669xRead15Ok : q669xRead15.Valid 2 Sample.sinc :=
  (Grid.certified64512.sinc.short 2 0x14ca6 (by decide +kernel))
private def q669xRead16 : Source := ((Grid.aux73728.sinc.slice 205 1).append 1 (Grid.aux67584.sinc.slice 205 1))
private theorem q669xRead16Ok : q669xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified73728.sinc.slice (i:=205) (m:=1) (by decide +kernel)).append (Grid.certified67584.sinc.slice (i:=205) (m:=1) (by decide +kernel)))
private def q669xRead17 : Source := (Grid.aux64512.th.pull 2 0x14ca6)
private theorem q669xRead17Ok : q669xRead17.Valid 2 Sample.th :=
  (Grid.certified64512.th.short 2 0x14ca6 (by decide +kernel))
private def q669xRead18 : Source := ((Grid.aux73728.th.slice 205 1).append 1 (Grid.aux67584.th.slice 205 1))
private theorem q669xRead18Ok : q669xRead18.Valid 2 Sample.th :=
  ((Grid.certified73728.th.slice (i:=205) (m:=1) (by decide +kernel)).append (Grid.certified67584.th.slice (i:=205) (m:=1) (by decide +kernel)))
def q669xInput : Cubes := ⟨⟨⟨0x040010800000000000000000000000000400120000000000,true⟩,⟨0x040012000000000000000000000000000400138000000000,true⟩⟩,⟨⟨0x0400000ac083126e00000000000000000400000ac083126e,true⟩,⟨0x0400000e147ae14800000000000000000400000e147ae148,true⟩⟩,⟨⟨0x040177f8000000000000000000000000040177f800000000,true⟩,⟨0x0402eef00000000000000000000000000402eef000000000,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040001000000000000000000000000000400008000000000,true⟩⟩⟩
def q669xContract : ContractData := ⟨⟨q669xRead1,q669xRead2⟩,⟨⟨0x040000057000000000000000000000000400000570000000,true⟩,⟨q669xRead3,q669xRead4⟩⟩,⟨⟨0x040001734000000000000000000000000400017340000000,true⟩,⟨q669xRead5,q669xRead6⟩⟩,⟨0x0400122e8ba2e85000000000000000000400122e8ba2e850,0x040017cf3cf3d08d0000000000000000040017cf3cf3d08d⟩,⟨q669xRead7,q669xRead8⟩,⟨⟨q669xRead9,⟨q669xRead10,q669xRead11⟩⟩,⟨q669xRead12,⟨q669xRead13,q669xRead14⟩⟩⟩,⟨q669xRead15,q669xRead16⟩,⟨q669xRead17,q669xRead18⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x0400091745d173d500000000000000000400091745d173d5,0x04001574503ab17600000000000000000400173d823a971a⟩,⟨0x04000000a6511f85000000000000000004000000987ed1dc,0x04000000ae4ff6cf000000000000000004000000ae4ff6cf⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040004fed4e79c92000000000000000004000537875309bd,true⟩⟩⟩
theorem q669xContractValid : q669xContract.Valid 2 := ⟨⟨q669xRead1Ok,q669xRead2Ok⟩,⟨q669xRead3Ok,q669xRead4Ok⟩,⟨q669xRead5Ok,q669xRead6Ok⟩,⟨q669xRead7Ok,q669xRead8Ok⟩,⟨⟨q669xRead9Ok,⟨q669xRead10Ok,q669xRead11Ok⟩⟩,⟨q669xRead12Ok,⟨q669xRead13Ok,q669xRead14Ok⟩⟩⟩,⟨q669xRead15Ok,q669xRead16Ok⟩,⟨q669xRead17Ok,q669xRead18Ok⟩⟩
theorem q669xCheck : Wide.empty q669xContract 2 .long q669xInput = true := by decide +kernel
theorem q669xDone  : Solved pMidFive .long 1 2 q669xInput := Wide.empty_correct q669xContractValid q669xCheck
end FreeOrder.FullInfo.Packed.GenFiveLong
