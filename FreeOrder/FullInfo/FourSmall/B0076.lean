import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q76xRead1 : Source := (((Grid.page0.discount.append 512 Grid.page8704.discount).append 1024 (Grid.page8192.discount.append 512 Grid.page10752.discount)).append 2048 Grid.page9728.discount)
private theorem q76xRead1Ok : q76xRead1.Valid 2560 Sample.v := (((Grid.verified0.1.append Grid.verified8704.1).append (Grid.verified8192.1.append Grid.verified10752.1)).append Grid.verified9728.1)
private def q76xRead2 : Source := (q76xRead1.block 8 0x9000600050002800280000000000000)
private theorem q76xRead2Ok : q76xRead2.Valid 8 Sample.v := (q76xRead1Ok.block (m:=8) (code:=0x9000600050002800280000000000000) (by decide +kernel))
private def q76xRead3 : Source := (((Grid.page0.discount.append 512 Grid.page9216.discount).append 1024 (Grid.page8704.discount.append 512 Grid.page11264.discount)).append 2048 Grid.page10752.discount)
private theorem q76xRead3Ok : q76xRead3.Valid 2560 Sample.v := (((Grid.verified0.1.append Grid.verified9216.1).append (Grid.verified8704.1.append Grid.verified11264.1)).append Grid.verified10752.1)
private def q76xRead4 : Source := (q76xRead3.block 8 0x8000700048002000200003000300030)
private theorem q76xRead4Ok : q76xRead4.Valid 8 Sample.v := (q76xRead3Ok.block (m:=8) (code:=0x8000700048002000200003000300030) (by decide +kernel))
private def q76xRead5 : Source := (Grid.page0.discount.pull 8 0x170cc3822110000000)
private theorem q76xRead5Ok : q76xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x170cc3822110000000)
private def q76xRead6 : Source := (Grid.page0.discount.pull 8 0x178d03a23118040201)
private theorem q76xRead6Ok : q76xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x178d03a23118040201)
private def q76xRead7 : Source := (((Grid.page0.discount.pull 3 0x0).append 3 (Grid.page5632.discount.pull 3 0x3064b25)).append 6 (Grid.page6144.discount.pull 2 0xc6b))
private theorem q76xRead7Ok : q76xRead7.Valid 8 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x0).append (Grid.verified5632.1.pullFull 3 0x3064b25)).append (Grid.verified6144.1.pullFull 2 0xc6b))
private def q76xRead8 : Source := (((Grid.page0.discount.pull 3 0x40201).append 3 (Grid.page5632.discount.pull 3 0x30a4d26)).append 6 (Grid.page6144.discount.pull 2 0xe6c))
private theorem q76xRead8Ok : q76xRead8.Valid 8 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x40201).append (Grid.verified5632.1.pullFull 3 0x30a4d26)).append (Grid.verified6144.1.pullFull 2 0xe6c))
private def q76xRead9 : Source := (((Grid.page0.discount.append 512 Grid.page8704.discount).append 1024 (Grid.page8192.discount.append 512 Grid.page10240.discount)).append 2048 Grid.page9728.discount)
private theorem q76xRead9Ok : q76xRead9.Valid 2560 Sample.v := (((Grid.verified0.1.append Grid.verified8704.1).append (Grid.verified8192.1.append Grid.verified10240.1)).append Grid.verified9728.1)
private def q76xRead10 : Source := (q76xRead9.block 8 0x8d207cd04e4025e025e000000000000)
private theorem q76xRead10Ok : q76xRead10.Valid 8 Sample.v := (q76xRead9Ok.block (m:=8) (code:=0x8d207cd04e4025e025e000000000000) (by decide +kernel))
private def q76xRead11 : Source := (((Grid.page0.discount.pull 3 0x0).append 3 (Grid.page8704.discount.pull 3 0x193bdde)).append 6 ((Grid.page11264.discount.slice 205 1).append 1 (Grid.page10240.discount.slice 466 1)))
private theorem q76xRead11Ok : q76xRead11.Valid 8 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x0).append (Grid.verified8704.1.pullFull 3 0x193bdde)).append ((Grid.verified11264.1.slice (i:=205) (m:=1) (by decide +kernel)).append (Grid.verified10240.1.slice (i:=466) (m:=1) (by decide +kernel))))
private def q76xRead12 : Source := (Grid.aux0.phi.pull 8 0x170cc3822110c06030)
private theorem q76xRead12Ok : q76xRead12.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x170cc3822110c06030 (by decide +kernel))
private def q76xRead13 : Source := (Grid.aux0.dphi.pull 8 0x170cc3822110c06030)
private theorem q76xRead13Ok : q76xRead13.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x170cc3822110c06030 (by decide +kernel))
private def q76xRead14 : Source := (Grid.aux0.dphi.pull 8 0x178d03a23118c46231)
private theorem q76xRead14Ok : q76xRead14.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x178d03a23118c46231 (by decide +kernel))
private def q76xRead15 : Source := (Grid.aux0.sinc.pull 8 0x170cc3822110c06030)
private theorem q76xRead15Ok : q76xRead15.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x170cc3822110c06030 (by decide +kernel))
private def q76xRead16 : Source := (Grid.aux0.sinc.pull 8 0x178d03a23118c46231)
private theorem q76xRead16Ok : q76xRead16.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x178d03a23118c46231 (by decide +kernel))
private def q76xRead17 : Source := (Grid.aux0.th.pull 8 0x170cc3822110c06030)
private theorem q76xRead17Ok : q76xRead17.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x170cc3822110c06030 (by decide +kernel))
private def q76xRead18 : Source := (Grid.aux0.th.pull 8 0x178d03a23118c46231)
private theorem q76xRead18Ok : q76xRead18.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x178d03a23118c46231 (by decide +kernel))
def q76xInput : Cubes := ⟨⟨⟨packedWord(8,42,288230376151711744,0x9c000000002a0000000008400000000228000000008a0000000000000000000000000000000000000000),true⟩,⟨packedWord(8,42,288230389036613632,0xa7400000002cd00000000894000000023d000000008f4000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288230409137060577,0x0),true⟩,⟨packedWord(8,0,288230422331200111,0x0),true⟩⟩,⟨⟨packedWord(8,40,288230376151711744,0x2000000000800000000070000000006800000000),true⟩,⟨packedWord(8,39,288230513590665216,0x4000000000800000000000000000000000000002000000001c0000000030000000005000000000),true⟩⟩,⟨⟨packedWord(8,40,288230376151711744,0x800000000080000000008000000000c000000000c000000000000000000000000000000000000000),true⟩,⟨packedWord(8,40,288230410511450112,0xf800000000b800000000f800000000f800000000d800000000000000000000000000000000000000),true⟩⟩⟩
def q76xContract : ContractData := ⟨⟨q76xRead2,q76xRead4⟩,⟨⟨packedWord(8,34,288230376151711744,0xb8000000330000000700000002200000008800000000000000000000000000000000),true⟩,⟨q76xRead5,q76xRead6⟩⟩,⟨⟨packedWord(8,41,288230376151711744,0xc03000000061ac0000002d8200000017250000000b9280000000000000000000000000000000000000),true⟩,⟨q76xRead7,q76xRead8⟩⟩,⟨packedWord(8,0,288256554999991893,0x0),packedWord(8,0,288267026539304589,0x0)⟩,⟨q76xRead10,q76xRead11⟩,⟨⟨q76xRead12,⟨q76xRead13,q76xRead14⟩⟩,⟨q76xRead12,⟨q76xRead13,q76xRead14⟩⟩⟩,⟨q76xRead15,q76xRead16⟩,⟨q76xRead17,q76xRead18⟩,⟨⟨packedWord(8,34,288231475663339520,0x586717e1cf33804fae1a20ede2ecaed8f9bb2bb63e40000000000000000000000000),packedWord(8,35,288231475663339520,0x40788b13e589eb6ce621e19691b893781f77126f03ee00000000000000000000000000)⟩,⟨packedWord(8,41,288242020603339132,0x346a0cd11da47dd58156c00000000001d4f3960320ea79cb019541bc4b1486a0de258a43506f12c521),packedWord(8,41,288246845638313198,0x51a840e9ad352c94c9d94000000000026514c12311328a60918ec0431299676021894cb3b010c4a659)⟩,⟨packedWord(8,43,288233190901478824,0x2e147ae14b05c28f5c2962b851eb852c570a3d70a5858bf258bf5a00000000000000000000000000000000),packedWord(8,43,288232575174967296,0x37aca7c20ba57e21f903e6126e978d6fb0f4cbd617661e997ac2ec00000000000249249249287627627628)⟩,⟨packedWord(8,40,288230376151711744,0xfd1ef6672cfccfccd92dfe38e26df3fdddb69ca1fdddb69ca1000000000000000000000000000000),true⟩,⟨packedWord(8,38,288230689811165065,0x524cd2bfa9987e98b310000000000771ecbad11dc7b2eb476f8409830bacfafdbcaa58f264b1),true⟩⟩⟩
theorem q76xContractValid : q76xContract.Valid 8 := ⟨⟨q76xRead2Ok,q76xRead4Ok⟩,⟨q76xRead5Ok,q76xRead6Ok⟩,⟨q76xRead7Ok,q76xRead8Ok⟩,⟨q76xRead10Ok,q76xRead11Ok⟩,⟨⟨q76xRead12Ok,⟨q76xRead13Ok,q76xRead14Ok⟩⟩,⟨q76xRead12Ok,⟨q76xRead13Ok,q76xRead14Ok⟩⟩⟩,⟨q76xRead15Ok,q76xRead16Ok⟩,⟨q76xRead17Ok,q76xRead18Ok⟩⟩
theorem q76xCheck : Quick.ContractData.empty q76xContract 8 .small q76xInput = true := by decide +kernel
theorem q76xDone  : Solved pMiddleFour .small 1 8 q76xInput := Quick.empty q76xContractValid q76xCheck
end FreeOrder.FullInfo.Packed.GenFourSmall
