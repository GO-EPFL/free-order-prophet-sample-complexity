import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q82xRead1 : Source := ⟨0x0150000000000000000000000000000001080,0x04000044e6c6648500000000000000000400005b47948d50,0x04000044e6c683e800000000000000000400005b4794ae5c⟩
private theorem q82xRead1Ok : q82xRead1.Valid 2 Sample.v :=
  ((Grid.verified4096.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=256) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead2 : Source := ⟨0x0180000000000000000000000000000001200,0x040000391f0edc0f0000000000000000040000531c6c8855,0x040000391f0ef9980000000000000000040000531c6ca906⟩
private theorem q82xRead2Ok : q82xRead2.Valid 2 Sample.v :=
  ((Grid.verified4608.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead3 : Source := ⟨0x05ff0000000000000000000000000000037b,0x040000affd3023250000000000000000040000cdf3f9f35c,0x040000affd303b160000000000000000040000cdf3fa03cd⟩
private theorem q82xRead3Ok : q82xRead3.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=379) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=511) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead4 : Source := ⟨0x06000000000000000000000000000000037c,0x040000aff230a81e0000000000000000040000cde71b1ab3,0x040000aff230c0120000000000000000040000cde71b2b28⟩
private theorem q82xRead4Ok : q82xRead4.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=380) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead5 : Source := ⟨0x01dc00000000000000000000000000000153,0x040000e3e9e024860000000000000000040000ebaa638a96,0x040000e3e9e02e500000000000000000040000ebaa6391d2⟩
private theorem q82xRead5Ok : q82xRead5.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=339) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=476) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead6 : Source := ⟨0x01dd00000000000000000000000000000154,0x040000e3dba1f8750000000000000000040000eb9ba95a2f,0x040000e3dba202440000000000000000040000eb9ba96170⟩
private theorem q82xRead6Ok : q82xRead6.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=340) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=477) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead7 : Source := ⟨0x0e0d00000000000000000000000000000bd6,0x0400006a60e63a2800000000000000000400007a2c13ddfc,0x0400006a60e65b3000000000000000000400007a2c13fe2c⟩
private theorem q82xRead7Ok : q82xRead7.Valid 2 Sample.v :=
  ((Grid.verified2560.1.slice (i:=470) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=13) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead8 : Source := ⟨0x0120100000000000000000000000000000e85,0x04000053173aeb190000000000000000040000674ea25f2d,0x04000053173b0bca0000000000000000040000674ea28049⟩
private theorem q82xRead8Ok : q82xRead8.Valid 2 Sample.v :=
  ((Grid.verified3584.1.slice (i:=133) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=1) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead9 : Source := ⟨0x05ff0000000000000000000000000000037b,0x040000919b7834f5000000000000000004000089cf09db95,0x040000919b799dab000000000000000004000089cf0bf45e⟩
private theorem q82xRead9Ok : q82xRead9.Valid 2 Sample.phi :=
  ((Grid.certified768.phi.slice (i:=123) (m:=1) (by decide +kernel)).append (Grid.certified1280.phi.slice (i:=255) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead10 : Source := ⟨0x05ff0000000000000000000000000000037b,0x04000033a3f268e600000000000000000400002fa01267ef,0x04000033a3f8853f00000000000000000400002fa0239673⟩
private theorem q82xRead10Ok : q82xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified768.dphi.slice (i:=123) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=255) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead11 : Source := ⟨0x06000000000000000000000000000000037c,0x04000033a59f08c200000000000000000400002fa197bbe9,0x04000033a5a5232300000000000000000400002fa1a8e0fd⟩
private theorem q82xRead11Ok : q82xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified768.dphi.slice (i:=124) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=0) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead12 : Source := ⟨0x06f2000000000000000000000000000004a9,0x04000094b7f99e9800000000000000000400008d6327979e,0x04000094b7fae80e00000000000000000400008d6329452a⟩
private theorem q82xRead12Ok : q82xRead12.Valid 2 Sample.phi :=
  ((Grid.certified1024.phi.slice (i:=169) (m:=1) (by decide +kernel)).append (Grid.certified1536.phi.slice (i:=242) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead13 : Source := ⟨0x06f2000000000000000000000000000004a9,0x04000035424b643300000000000000000400003175cbc982,0x04000035425008b700000000000000000400003175d5a18b⟩
private theorem q82xRead13Ok : q82xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified1024.dphi.slice (i:=169) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=242) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead14 : Source := ⟨0x06f3000000000000000000000000000004aa,0x040000354407f7e700000000000000000400003177630569,0x04000035440c9b3a000000000000000004000031776cd973⟩
private theorem q82xRead14Ok : q82xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified1024.dphi.slice (i:=170) (m:=1) (by decide +kernel)).append (Grid.certified1536.dphi.slice (i:=243) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead15 : Source := ⟨0x05ff0000000000000000000000000000037b,0x040000d5806a1eca0000000000000000040000e611ebd1cb,0x040000d5806a5eae0000000000000000040000e611ec1d61⟩
private theorem q82xRead15Ok : q82xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified768.sinc.slice (i:=123) (m:=1) (by decide +kernel)).append (Grid.certified1280.sinc.slice (i:=255) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead16 : Source := ⟨0x06f3000000000000000000000000000004aa,0x040000cfa6d39c3b0000000000000000040000de10447c8e,0x040000cfa6d3d8400000000000000000040000de1044c26a⟩
private theorem q82xRead16Ok : q82xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified1024.sinc.slice (i:=170) (m:=1) (by decide +kernel)).append (Grid.certified1536.sinc.slice (i:=243) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead17 : Source := ⟨0x05ff0000000000000000000000000000037b,0x0400007e85cf51bb00000000000000000400007f7f6546b8,0x0400007e85cf7e9d00000000000000000400007f7f657527⟩
private theorem q82xRead17Ok : q82xRead17.Valid 2 Sample.th :=
  ((Grid.certified768.th.slice (i:=123) (m:=1) (by decide +kernel)).append (Grid.certified1280.th.slice (i:=255) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
private def q82xRead18 : Source := ⟨0x06f3000000000000000000000000000004aa,0x0400007e066c772b00000000000000000400007f19ead54e,0x0400007e066ca36300000000000000000400007f19eb0315⟩
private theorem q82xRead18Ok : q82xRead18.Valid 2 Sample.th :=
  ((Grid.certified1024.th.slice (i:=170) (m:=1) (by decide +kernel)).append (Grid.certified1536.th.slice (i:=243) (m:=1) (by decide +kernel))).rewrite (by decide +kernel)
def q82xInput : Cubes := ⟨⟨⟨0x040001500000000000000000000000000400010800000000,true⟩,⟨0x040001800000000000000000000000000400012000000000,true⟩⟩,⟨⟨0x040000999999999900000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x0400007bb8e38e3800000000000000000400004639c71c71,true⟩,⟨0x0400009a638e38e300000000000000000400006795555554,true⟩⟩,⟨⟨0x0400004df4e797ca000000000000000004000046127f11ac,true⟩,⟨0x0400007000446601000000000000000004000050a3e67fdb,true⟩⟩⟩
def q82xContract : ContractData := ⟨⟨q82xRead1,q82xRead2⟩,⟨⟨0x0400005ff0000000000000000000000004000037b0000000,true⟩,⟨q82xRead3,q82xRead4⟩⟩,⟨⟨0x0400001dc000000000000000000000000400001530000000,true⟩,⟨q82xRead5,q82xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040001aaaaaaaaad00000000000000000400021555555558⟩,⟨q82xRead7,q82xRead8⟩,⟨⟨q82xRead9,⟨q82xRead10,q82xRead11⟩⟩,⟨q82xRead12,⟨q82xRead13,q82xRead14⟩⟩⟩,⟨q82xRead15,q82xRead16⟩,⟨q82xRead17,q82xRead18⟩,⟨⟨0x0400011e250b86ff000000000000000004000131cc6aea80,0x040001356ab9932600000000000000000400014b77473894⟩,⟨0x040000942a74f6e3000000000000000004000084371d051f,0x040000be00f59d090000000000000000040000d0b94accf5⟩,⟨0x040001a87c8ba733000000000000000004000278b04bca7b,0x040001ebd717e6fd00000000000000000400034f558a4ab9⟩,⟨0x040000b2003560f20000000000000000040000d20f1491c1,true⟩,⟨0x0400008bc3548da6000000000000000004000072eb8c0f35,true⟩⟩⟩
theorem q82xContractValid : q82xContract.Valid 2 := ⟨⟨q82xRead1Ok,q82xRead2Ok⟩,⟨q82xRead3Ok,q82xRead4Ok⟩,⟨q82xRead5Ok,q82xRead6Ok⟩,⟨q82xRead7Ok,q82xRead8Ok⟩,⟨⟨q82xRead9Ok,⟨q82xRead10Ok,q82xRead11Ok⟩⟩,⟨q82xRead12Ok,⟨q82xRead13Ok,q82xRead14Ok⟩⟩⟩,⟨q82xRead15Ok,q82xRead16Ok⟩,⟨q82xRead17Ok,q82xRead18Ok⟩⟩
theorem q82xCheck : q82xContract.empty 2 .small q82xInput = true := by decide +kernel
theorem q82xDone  : Solved p13 .small 79 2 q82xInput := q82xContractValid.empty q82xCheck
end FreeOrder.FullInfo.Packed.GenSmall13
