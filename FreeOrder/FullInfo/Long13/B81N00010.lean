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
private def q234xRead1 : Source := (Grid.page1536.discount.slice 0 1)
private theorem q234xRead1Ok : q234xRead1.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q234xRead2 : Source := (Grid.page1536.discount.slice 384 1)
private theorem q234xRead2Ok : q234xRead2.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=384) (m:=1) (by decide +kernel))
private def q234xRead3 : Source := (Grid.page0.discount.slice 15 1)
private theorem q234xRead3Ok : q234xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=15) (m:=1) (by decide +kernel))
private def q234xRead4 : Source := (Grid.page0.discount.slice 16 1)
private theorem q234xRead4Ok : q234xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=16) (m:=1) (by decide +kernel))
private def q234xRead5 : Source := (Grid.page0.discount.slice 0 1)
private theorem q234xRead5Ok : q234xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q234xRead6 : Source := (Grid.page0.discount.slice 1 1)
private theorem q234xRead6Ok : q234xRead6.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q234xRead7 : Source := (Grid.aux1792.phi.slice 128 1)
private theorem q234xRead7Ok : q234xRead7.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=128) (m:=1) (by decide +kernel))
private def q234xRead8 : Source := (Grid.aux1792.dphi.slice 128 1)
private theorem q234xRead8Ok : q234xRead8.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=128) (m:=1) (by decide +kernel))
private def q234xRead9 : Source := (Grid.aux1792.dphi.slice 129 1)
private theorem q234xRead9Ok : q234xRead9.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=129) (m:=1) (by decide +kernel))
private def q234xRead10 : Source := (Grid.aux1792.sinc.slice 128 1)
private theorem q234xRead10Ok : q234xRead10.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=128) (m:=1) (by decide +kernel))
private def q234xRead11 : Source := (Grid.aux1792.sinc.slice 129 1)
private theorem q234xRead11Ok : q234xRead11.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=129) (m:=1) (by decide +kernel))
private def q234xRead12 : Source := (Grid.aux1792.th.slice 128 1)
private theorem q234xRead12Ok : q234xRead12.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=128) (m:=1) (by decide +kernel))
private def q234xRead13 : Source := (Grid.aux1792.th.slice 129 1)
private theorem q234xRead13Ok : q234xRead13.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=129) (m:=1) (by decide +kernel))
def q234xInput : Cubes := ⟨⟨⟨0x0400006000000000,true⟩,⟨0x0400007800000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400012c00000002,true⟩⟩,⟨⟨0x0400002959d188de,true⟩,⟨0x040000303f532bdf,true⟩⟩⟩
def q234xContract : ContractData := ⟨⟨q234xRead1,q234xRead2⟩,⟨⟨0x04000000f0000000,true⟩,⟨q234xRead3,q234xRead4⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q234xRead5,q234xRead6⟩⟩,⟨0x040001aaaaaaaaac,0x0400021555555558⟩,⟨q234xRead5,q234xRead5⟩,⟨⟨q234xRead7,⟨q234xRead8,q234xRead9⟩⟩,⟨q234xRead7,⟨q234xRead8,q234xRead9⟩⟩⟩,⟨q234xRead10,q234xRead11⟩,⟨q234xRead12,q234xRead13⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000d555555554,0x0400010aaaaaaaac⟩,⟨0x0400010624dd2f18,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040000b363eddd16,true⟩⟩⟩
theorem q234xContractValid : q234xContract.Valid 1 := ⟨⟨q234xRead1Ok,q234xRead2Ok⟩,⟨q234xRead3Ok,q234xRead4Ok⟩,⟨q234xRead5Ok,q234xRead6Ok⟩,⟨q234xRead5Ok,q234xRead5Ok⟩,⟨⟨q234xRead7Ok,⟨q234xRead8Ok,q234xRead9Ok⟩⟩,⟨q234xRead7Ok,⟨q234xRead8Ok,q234xRead9Ok⟩⟩⟩,⟨q234xRead10Ok,q234xRead11Ok⟩,⟨q234xRead12Ok,q234xRead13Ok⟩⟩
theorem q234xCheck : Quick.ContractData.empty q234xContract 1 .long q234xInput = true := by decide +kernel
theorem q234xDone  : Solved p13 .long 81 1 q234xInput := Quick.empty q234xContractValid q234xCheck
end FreeOrder.FullInfo.Packed.GenLong13
