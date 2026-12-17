import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q98xRead1 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.slice 256 1))
private theorem q98xRead1Ok : q98xRead1.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q98xRead2 : Source := ((Grid.page0.discount.slice 384 1).append 1 (Grid.page1024.discount.slice 128 1))
private theorem q98xRead2Ok : q98xRead2.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q98xRead3 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q98xRead3Ok : q98xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q98xRead4 : Source := (Grid.page0.discount.pull 2 0x201)
private theorem q98xRead4Ok : q98xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x201)
private def q98xRead5 : Source := ((Grid.aux256.phi.slice 128 1).append 1 (Grid.aux1024.phi.slice 128 1))
private theorem q98xRead5Ok : q98xRead5.Valid 2 Sample.phi :=
  ((Grid.certified256.phi.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified1024.phi.slice (i:=128) (m:=1) (by decide +kernel)))
private def q98xRead6 : Source := ((Grid.aux256.dphi.slice 128 1).append 1 (Grid.aux1024.dphi.slice 128 1))
private theorem q98xRead6Ok : q98xRead6.Valid 2 Sample.dphi :=
  ((Grid.certified256.dphi.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=128) (m:=1) (by decide +kernel)))
private def q98xRead7 : Source := ((Grid.aux256.dphi.slice 129 1).append 1 (Grid.aux1024.dphi.slice 129 1))
private theorem q98xRead7Ok : q98xRead7.Valid 2 Sample.dphi :=
  ((Grid.certified256.dphi.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=129) (m:=1) (by decide +kernel)))
private def q98xRead8 : Source := ((Grid.aux256.sinc.slice 128 1).append 1 (Grid.aux1024.sinc.slice 128 1))
private theorem q98xRead8Ok : q98xRead8.Valid 2 Sample.sinc :=
  ((Grid.certified256.sinc.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified1024.sinc.slice (i:=128) (m:=1) (by decide +kernel)))
private def q98xRead9 : Source := ((Grid.aux256.sinc.slice 129 1).append 1 (Grid.aux1024.sinc.slice 129 1))
private theorem q98xRead9Ok : q98xRead9.Valid 2 Sample.sinc :=
  ((Grid.certified256.sinc.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.certified1024.sinc.slice (i:=129) (m:=1) (by decide +kernel)))
private def q98xRead10 : Source := ((Grid.aux256.th.slice 128 1).append 1 (Grid.aux1024.th.slice 128 1))
private theorem q98xRead10Ok : q98xRead10.Valid 2 Sample.th :=
  ((Grid.certified256.th.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified1024.th.slice (i:=128) (m:=1) (by decide +kernel)))
private def q98xRead11 : Source := ((Grid.aux256.th.slice 129 1).append 1 (Grid.aux1024.th.slice 129 1))
private theorem q98xRead11Ok : q98xRead11.Valid 2 Sample.th :=
  ((Grid.certified256.th.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.certified1024.th.slice (i:=129) (m:=1) (by decide +kernel)))
def q98xInput : Cubes := ⟨⟨⟨0x040000300000000000000000000000000400000000000000,true⟩,⟨0x040000480000000000000000000000000400001800000000,true⟩⟩,⟨⟨0x04000063d70a3d70000000000000000004000063d70a3d70,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x040000c00000000000000000000000000400004000000000,true⟩,⟨0x040000db13b13b1500000000000000000400005000000001,true⟩⟩,⟨⟨0x0400001c6f8bdfa1000000000000000004000008f6ad0603,true⟩,⟨0x0400002e03acf76f00000000000000000400000d8d054cd6,true⟩⟩⟩
def q98xContract : ContractData := ⟨⟨q98xRead1,q98xRead2⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q98xRead3,q98xRead4⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q98xRead3,q98xRead4⟩⟩,⟨0x040002155555555300000000000000000400021555555553,0x040002906906906e0000000000000000040002906906906e⟩,⟨q98xRead3,q98xRead3⟩,⟨⟨q98xRead5,⟨q98xRead6,q98xRead7⟩⟩,⟨q98xRead5,⟨q98xRead6,q98xRead7⟩⟩⟩,⟨q98xRead8,q98xRead9⟩,⟨q98xRead10,q98xRead11⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x0400010aaaaaaaa800000000000000000400010aaaaaaaa8,0x040001483483483700000000000000000400014834834837⟩,⟨0x04000162fc962fc6000000000000000004000428f5c28f48,0x040001555555555600000000000000000400040000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x0400009c40fd870600000000000000000400005a79fee658,true⟩⟩⟩
theorem q98xContractValid : q98xContract.Valid 2 := ⟨⟨q98xRead1Ok,q98xRead2Ok⟩,⟨q98xRead3Ok,q98xRead4Ok⟩,⟨q98xRead3Ok,q98xRead4Ok⟩,⟨q98xRead3Ok,q98xRead3Ok⟩,⟨⟨q98xRead5Ok,⟨q98xRead6Ok,q98xRead7Ok⟩⟩,⟨q98xRead5Ok,⟨q98xRead6Ok,q98xRead7Ok⟩⟩⟩,⟨q98xRead8Ok,q98xRead9Ok⟩,⟨q98xRead10Ok,q98xRead11Ok⟩⟩
theorem q98xCheck : q98xContract.empty 2 .small q98xInput = true := by decide +kernel
theorem q98xDone  : Solved p12 .small 78 2 q98xInput := q98xContractValid.empty q98xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
