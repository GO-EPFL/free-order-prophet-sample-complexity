import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q139xRead1 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q139xRead1Ok : q139xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q139xRead2 : Source := ⟨0x0300,0x040000d43b409194,0x040000d43b40a033⟩
private theorem q139xRead2Ok : q139xRead2.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q139xRead3 : Source := ⟨0x01,0x040000fff0007ffc,0x040000fff0008001⟩
private theorem q139xRead3Ok : q139xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q139xRead4 : Source := ⟨0x0300,0x0400008863b58b35,0x0400008863b7e83b⟩
private theorem q139xRead4Ok : q139xRead4.Valid 1 Sample.phi :=
  (Grid.certified768.phi.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q139xRead5 : Source := ⟨0x0300,0x0400002ee6b8e5c5,0x0400002ee6cfbe56⟩
private theorem q139xRead5Ok : q139xRead5.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q139xRead6 : Source := ⟨0x0301,0x0400002ee8372f80,0x0400002ee84dfa18⟩
private theorem q139xRead6Ok : q139xRead6.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q139xRead7 : Source := ⟨0x0300,0x040000e96ea75445,0x040000e96ea7a241⟩
private theorem q139xRead7Ok : q139xRead7.Valid 1 Sample.sinc :=
  (Grid.certified768.sinc.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q139xRead8 : Source := ⟨0x0301,0x040000e96796570d,0x040000e96796a504⟩
private theorem q139xRead8Ok : q139xRead8.Valid 1 Sample.sinc :=
  (Grid.certified768.sinc.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q139xRead9 : Source := ⟨0x0300,0x0400007fa055f785,0x0400007fa0562627⟩
private theorem q139xRead9Ok : q139xRead9.Valid 1 Sample.th :=
  (Grid.certified768.th.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q139xRead10 : Source := ⟨0x0301,0x0400007fa0165faa,0x0400007fa0168e4b⟩
private theorem q139xRead10Ok : q139xRead10.Valid 1 Sample.th :=
  (Grid.certified768.th.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
def q139xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400003000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c800000001,true⟩⟩,⟨⟨0x04000016e8b54a03,true⟩,⟨0x04000033a6e6f2c2,true⟩⟩⟩
def q139xContract : ContractData := ⟨⟨q139xRead1,q139xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q139xRead1,q139xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q139xRead1,q139xRead3⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q139xRead1,q139xRead1⟩,⟨⟨q139xRead4,⟨q139xRead5,q139xRead6⟩⟩,⟨q139xRead4,⟨q139xRead5,q139xRead6⟩⟩⟩,⟨q139xRead7,q139xRead8⟩,⟨q139xRead9,q139xRead10⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x0400010aaaaaaaac⟩,⟨0x0400028f5c28f5bc,0x0400020000000000⟩,⟨0x0400000000000000,true⟩,⟨0x0400007fd0221fdb,true⟩⟩⟩
theorem q139xContractValid : q139xContract.Valid 1 := ⟨⟨q139xRead1Ok,q139xRead2Ok⟩,⟨q139xRead1Ok,q139xRead3Ok⟩,⟨q139xRead1Ok,q139xRead3Ok⟩,⟨q139xRead1Ok,q139xRead1Ok⟩,⟨⟨q139xRead4Ok,⟨q139xRead5Ok,q139xRead6Ok⟩⟩,⟨q139xRead4Ok,⟨q139xRead5Ok,q139xRead6Ok⟩⟩⟩,⟨q139xRead7Ok,q139xRead8Ok⟩,⟨q139xRead9Ok,q139xRead10Ok⟩⟩
theorem q139xCheck : q139xContract.empty 1 .small q139xInput = true := by decide +kernel
theorem q139xDone  : Solved p13 .small 82 1 q139xInput := q139xContractValid.empty q139xCheck
end FreeOrder.FullInfo.Packed.GenSmall13
