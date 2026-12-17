import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q104xRead1 : Source := ⟨0x030000000000000000000000000000000000,0x040000d43b40919400000000000000000400010000000000,0x040000d43b40a03300000000000000000400010000000000⟩
private theorem q104xRead1Ok : q104xRead1.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q104xRead2 : Source := ⟨0x060000000000000000000000000000000180,0x040000aff230a81e0000000000000000040000e91734fe52,0x040000aff230c0120000000000000000040000e91735066c⟩
private theorem q104xRead2Ok : q104xRead2.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q104xRead3 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q104xRead3Ok : q104xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q104xRead4 : Source := ⟨0x0,0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩
private theorem q104xRead4Ok : q104xRead4.Valid 2 Sample.v :=
  (q104xRead3Ok.append q104xRead3Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q104xRead5 : Source := ⟨0x01,0x040000fff0007ffc,0x040000fff0008001⟩
private theorem q104xRead5Ok : q104xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q104xRead6 : Source := ⟨0x0100000000000000000000000000000001,0x040000fff0007ffc0000000000000000040000fff0007ffc,0x040000fff00080010000000000000000040000fff0008001⟩
private theorem q104xRead6Ok : q104xRead6.Valid 2 Sample.v :=
  (q104xRead5Ok.append q104xRead5Ok).copyFrom (flags:=0x0100000000000000000000000000000000) (stages:=[]) (by decide +kernel)
private def q104xRead7 : Source := ⟨0x060000000000000000000000000000000180,0x040000919eb281bd0000000000000000040000841872029f,0x040000919eb3ea49000000000000000004000084187659cb⟩
private theorem q104xRead7Ok : q104xRead7.Valid 2 Sample.phi :=
  ((Grid.certified256.phi.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified1536.phi.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q104xRead8 : Source := ⟨0x060000000000000000000000000000000180,0x04000033a59f08c200000000000000000400002cb944338a,0x04000033a5a5232300000000000000000400002cb99c7561⟩
private theorem q104xRead8Ok : q104xRead8.Valid 2 Sample.dphi :=
  ((Grid.certified256.dphi.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q104xRead9 : Source := ⟨0x060100000000000000000000000000000181,0x04000033a74bb92600000000000000000400002cbaad84c7,0x04000033a751d18800000000000000000400002cbb0551d5⟩
private theorem q104xRead9Ok : q104xRead9.Valid 2 Sample.dphi :=
  ((Grid.certified256.dphi.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=1) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q104xRead10 : Source := ⟨0x060000000000000000000000000000000180,0x040000d57a28aa7a0000000000000000040000f45dca662a,0x040000d57a28ea5b0000000000000000040000f45dcabc96⟩
private theorem q104xRead10Ok : q104xRead10.Valid 2 Sample.sinc :=
  ((Grid.certified256.sinc.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified1536.sinc.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q104xRead11 : Source := ⟨0x060100000000000000000000000000000181,0x040000d573e776c10000000000000000040000f456462a39,0x040000d573e7b69d0000000000000000040000f456468095⟩
private theorem q104xRead11Ok : q104xRead11.Valid 2 Sample.sinc :=
  ((Grid.certified256.sinc.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.certified1536.sinc.slice (i:=1) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q104xRead12 : Source := ⟨0x060000000000000000000000000000000180,0x0400007e8552e1d300000000000000000400007fe805444a,0x0400007e85530eb500000000000000000400007fe80573a6⟩
private theorem q104xRead12Ok : q104xRead12.Valid 2 Sample.th :=
  ((Grid.certified256.th.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.certified1536.th.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q104xRead13 : Source := ⟨0x060100000000000000000000000000000181,0x0400007e84d65e5300000000000000000400007fe7e54813,0x0400007e84d68b3400000000000000000400007fe7e57769⟩
private theorem q104xRead13Ok : q104xRead13.Valid 2 Sample.th :=
  ((Grid.certified256.th.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.certified1536.th.slice (i:=1) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
def q104xInput : Cubes := ⟨⟨⟨0x040000300000000000000000000000000400000000000000,true⟩,⟨0x040000600000000000000000000000000400001800000000,true⟩⟩,⟨⟨0x040000999999999900000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040000a40000000000000000000000000400004000000000,true⟩,⟨0x040000c80000000100000000000000000400006400000001,true⟩⟩,⟨⟨0x0400001e0d2d546c00000000000000000400000d4246dee2,true⟩,⟨0x0400002c7319dc0700000000000000000400001d051bde96,true⟩⟩⟩
def q104xContract : ContractData := ⟨⟨q104xRead1,q104xRead2⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q104xRead4,q104xRead6⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q104xRead4,q104xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040001aaaaaaaaad00000000000000000400021555555558⟩,⟨q104xRead4,q104xRead4⟩,⟨⟨q104xRead7,⟨q104xRead8,q104xRead9⟩⟩,⟨q104xRead7,⟨q104xRead8,q104xRead9⟩⟩⟩,⟨q104xRead10,q104xRead11⟩,⟨q104xRead12,q104xRead13⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c5,0x040000d55555555600000000000000000400010aaaaaaaac⟩,⟨0x040001999999999700000000000000000400051eb851eb6a,0x0400018f9c18f9c200000000000000000400040000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000900beb3f6e00000000000000000400005a79fee658,true⟩⟩⟩
theorem q104xContractValid : q104xContract.Valid 2 := ⟨⟨q104xRead1Ok,q104xRead2Ok⟩,⟨q104xRead4Ok,q104xRead6Ok⟩,⟨q104xRead4Ok,q104xRead6Ok⟩,⟨q104xRead4Ok,q104xRead4Ok⟩,⟨⟨q104xRead7Ok,⟨q104xRead8Ok,q104xRead9Ok⟩⟩,⟨q104xRead7Ok,⟨q104xRead8Ok,q104xRead9Ok⟩⟩⟩,⟨q104xRead10Ok,q104xRead11Ok⟩,⟨q104xRead12Ok,q104xRead13Ok⟩⟩
theorem q104xCheck : q104xContract.empty 2 .small q104xInput = true := by decide +kernel
theorem q104xDone  : Solved p13 .small 80 2 q104xInput := q104xContractValid.empty q104xCheck
end FreeOrder.FullInfo.Packed.GenSmall13
