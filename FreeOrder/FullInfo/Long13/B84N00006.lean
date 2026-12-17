import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q319xRead1 : Source := (Grid.page0.discount.slice 0 1)
private theorem q319xRead1Ok : q319xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q319xRead2 : Source := (Grid.page1536.discount.slice 0 1)
private theorem q319xRead2Ok : q319xRead2.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q319xRead3 : Source := (Grid.page0.discount.slice 1 1)
private theorem q319xRead3Ok : q319xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q319xRead4 : Source := (Grid.aux1536.phi.slice 0 1)
private theorem q319xRead4Ok : q319xRead4.Valid 1 Sample.phi :=
  (Grid.certified1536.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q319xRead5 : Source := (Grid.aux1536.dphi.slice 0 1)
private theorem q319xRead5Ok : q319xRead5.Valid 1 Sample.dphi :=
  (Grid.certified1536.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q319xRead6 : Source := (Grid.aux1536.dphi.slice 1 1)
private theorem q319xRead6Ok : q319xRead6.Valid 1 Sample.dphi :=
  (Grid.certified1536.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q319xRead7 : Source := (Grid.aux1536.sinc.slice 0 1)
private theorem q319xRead7Ok : q319xRead7.Valid 1 Sample.sinc :=
  (Grid.certified1536.sinc.slice (i:=0) (m:=1) (by decide +kernel))
private def q319xRead8 : Source := (Grid.aux1536.sinc.slice 1 1)
private theorem q319xRead8Ok : q319xRead8.Valid 1 Sample.sinc :=
  (Grid.certified1536.sinc.slice (i:=1) (m:=1) (by decide +kernel))
private def q319xRead9 : Source := (Grid.aux1536.th.slice 0 1)
private theorem q319xRead9Ok : q319xRead9.Valid 1 Sample.th :=
  (Grid.certified1536.th.slice (i:=0) (m:=1) (by decide +kernel))
private def q319xRead10 : Source := (Grid.aux1536.th.slice 1 1)
private theorem q319xRead10Ok : q319xRead10.Valid 1 Sample.th :=
  (Grid.certified1536.th.slice (i:=1) (m:=1) (by decide +kernel))
def q319xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400006000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400019000000002,true⟩⟩,⟨⟨0x0400002247f3a6ad,true⟩,⟨0x0400006737124f67,true⟩⟩⟩
def q319xContract : ContractData := ⟨⟨q319xRead1,q319xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q319xRead1,q319xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q319xRead1,q319xRead3⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q319xRead1,q319xRead1⟩,⟨⟨q319xRead4,⟨q319xRead5,q319xRead6⟩⟩,⟨q319xRead4,⟨q319xRead5,q319xRead6⟩⟩⟩,⟨q319xRead7,q319xRead8⟩,⟨q319xRead9,q319xRead10⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x0400010aaaaaaaac⟩,⟨0x04000147ae147adf,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040000b3f8686a00,true⟩⟩⟩
theorem q319xContractValid : q319xContract.Valid 1 := ⟨⟨q319xRead1Ok,q319xRead2Ok⟩,⟨q319xRead1Ok,q319xRead3Ok⟩,⟨q319xRead1Ok,q319xRead3Ok⟩,⟨q319xRead1Ok,q319xRead1Ok⟩,⟨⟨q319xRead4Ok,⟨q319xRead5Ok,q319xRead6Ok⟩⟩,⟨q319xRead4Ok,⟨q319xRead5Ok,q319xRead6Ok⟩⟩⟩,⟨q319xRead7Ok,q319xRead8Ok⟩,⟨q319xRead9Ok,q319xRead10Ok⟩⟩
theorem q319xCheck : Quick.ContractData.empty q319xContract 1 .long q319xInput = true := by decide +kernel
theorem q319xDone  : Solved p13 .long 84 1 q319xInput := Quick.empty q319xContractValid q319xCheck
end FreeOrder.FullInfo.Packed.GenLong13
