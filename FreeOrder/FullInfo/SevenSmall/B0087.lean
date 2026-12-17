import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q87xRead1 : Source := (((Grid.page0.discount.pull 3 0x483c0c0).append 3 (Grid.page512.discount.pull 3 0x4020100)).append 6 (Grid.page0.discount.slice 480 1))
private theorem q87xRead1Ok : q87xRead1.Valid 7 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x483c0c0).append (Grid.verified512.1.pullFull 3 0x4020100)).append (Grid.verified0.1.slice (i:=480) (m:=1) (by decide +kernel)))
private def q87xRead2 : Source := (((Grid.page0.discount.slice 240 1).append 1 (Grid.page512.discount.slice 16 1)).append 2 ((Grid.page0.discount.slice 384 1).append 1 (Grid.page512.discount.pull 4 0x2058381c0)))
private theorem q87xRead2Ok : q87xRead2.Valid 7 Sample.v :=
  (((Grid.verified0.1.slice (i:=240) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=16) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 4 0x2058381c0)))
private def q87xRead3 : Source := (Grid.page0.discount.pull 7 0x0)
private theorem q87xRead3Ok : q87xRead3.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x0)
private def q87xRead4 : Source := (Grid.page0.discount.pull 7 0x40201008040201)
private theorem q87xRead4Ok : q87xRead4.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x40201008040201)
private def q87xRead5 : Source := (((Grid.page0.discount.pull 3 0x1821c09).append 3 (Grid.page512.discount.pull 3 0x442211)).append 6 (Grid.page0.discount.slice 270 1))
private theorem q87xRead5Ok : q87xRead5.Valid 7 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x1821c09).append (Grid.verified512.1.pullFull 3 0x442211)).append (Grid.verified0.1.slice (i:=270) (m:=1) (by decide +kernel)))
private def q87xRead6 : Source := (((Grid.page0.discount.pull 3 0x1861e0a).append 3 (Grid.page512.discount.pull 3 0x482412)).append 6 (Grid.page0.discount.slice 271 1))
private theorem q87xRead6Ok : q87xRead6.Valid 7 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x1861e0a).append (Grid.verified512.1.pullFull 3 0x482412)).append (Grid.verified0.1.slice (i:=271) (m:=1) (by decide +kernel)))
private def q87xRead7 : Source := (((Grid.page0.discount.pull 3 0x3a72673).append 3 (Grid.page512.discount.pull 3 0x2a166b9)).append 6 (Grid.page0.discount.slice 425 1))
private theorem q87xRead7Ok : q87xRead7.Valid 7 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x3a72673).append (Grid.verified512.1.pullFull 3 0x2a166b9)).append (Grid.verified0.1.slice (i:=425) (m:=1) (by decide +kernel)))
private def q87xRead8 : Source := ((Grid.page0.discount.pull 3 0x563b6b6).append 3 (Grid.page512.discount.pull 4 0xe48b0d8b))
private theorem q87xRead8Ok : q87xRead8.Valid 7 Sample.v :=
  ((Grid.verified0.1.pullFull 3 0x563b6b6).append (Grid.verified512.1.pullFull 4 0xe48b0d8b))
private def q87xRead9 : Source := (Grid.aux0.phi.pull 7 0x8c7a391a09c6839)
private theorem q87xRead9Ok : q87xRead9.Valid 7 Sample.phi :=
  (Grid.certified0.phi.short 7 0x8c7a391a09c6839 (by decide +kernel))
private def q87xRead10 : Source := (Grid.aux0.dphi.pull 7 0x8c7a391a09c6839)
private theorem q87xRead10Ok : q87xRead10.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x8c7a391a09c6839 (by decide +kernel))
private def q87xRead11 : Source := (Grid.aux0.dphi.pull 7 0x907c3a1a8a06a3a)
private theorem q87xRead11Ok : q87xRead11.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0x907c3a1a8a06a3a (by decide +kernel))
private def q87xRead12 : Source := (Grid.aux0.phi.pull 7 0xd8ae4c230d8984c)
private theorem q87xRead12Ok : q87xRead12.Valid 7 Sample.phi :=
  (Grid.certified0.phi.short 7 0xd8ae4c230d8984c (by decide +kernel))
private def q87xRead13 : Source := (Grid.aux0.dphi.pull 7 0xd8ae4c230d8984c)
private theorem q87xRead13Ok : q87xRead13.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0xd8ae4c230d8984c (by decide +kernel))
private def q87xRead14 : Source := (Grid.aux0.dphi.pull 7 0xdcb04d238dc9a4d)
private theorem q87xRead14Ok : q87xRead14.Valid 7 Sample.dphi :=
  (Grid.certified0.dphi.short 7 0xdcb04d238dc9a4d (by decide +kernel))
private def q87xRead15 : Source := (Grid.aux0.sinc.pull 7 0x8c7a391a09c6839)
private theorem q87xRead15Ok : q87xRead15.Valid 7 Sample.sinc :=
  (Grid.certified0.sinc.short 7 0x8c7a391a09c6839 (by decide +kernel))
private def q87xRead16 : Source := (Grid.aux0.sinc.pull 7 0xdcb04d238dc9a4d)
private theorem q87xRead16Ok : q87xRead16.Valid 7 Sample.sinc :=
  (Grid.certified0.sinc.short 7 0xdcb04d238dc9a4d (by decide +kernel))
private def q87xRead17 : Source := (Grid.aux0.th.pull 7 0x8c7a391a09c6839)
private theorem q87xRead17Ok : q87xRead17.Valid 7 Sample.th :=
  (Grid.certified0.th.short 7 0x8c7a391a09c6839 (by decide +kernel))
private def q87xRead18 : Source := (Grid.aux0.th.pull 7 0xdcb04d238dc9a4d)
private theorem q87xRead18Ok : q87xRead18.Valid 7 Sample.th :=
  (Grid.certified0.th.short 7 0xdcb04d238dc9a4d (by decide +kernel))
private def q87xRead19 : Source := ((Grid.page0.discount.pull 3 0x543f0d8).append 3 (Grid.page512.discount.pull 4 0x84c2c160))
private theorem q87xRead19Ok : q87xRead19.Valid 7 Sample.v :=
  ((Grid.verified0.1.pullFull 3 0x543f0d8).append (Grid.verified512.1.pullFull 4 0x84c2c160))
private def q87xRead20 : Source := (((Grid.page0.price.pull 3 0x483c0c0).append 3 (Grid.page512.price.pull 3 0x4020100)).append 6 (Grid.page0.price.slice 480 1))
private theorem q87xRead20Ok : q87xRead20.Valid 7 Sample.U :=
  (((Grid.verified0.2.pullFull 3 0x483c0c0).append (Grid.verified512.2.pullFull 3 0x4020100)).append (Grid.verified0.2.slice (i:=480) (m:=1) (by decide +kernel)))
private def q87xRead21 : Source := (((Grid.page0.price.slice 241 1).append 1 (Grid.page512.price.slice 17 1)).append 2 ((Grid.page0.price.slice 385 1).append 1 (Grid.page512.price.pull 4 0x20d8783c1)))
private theorem q87xRead21Ok : q87xRead21.Valid 7 Sample.U :=
  (((Grid.verified0.2.slice (i:=241) (m:=1) (by decide +kernel)).append (Grid.verified512.2.slice (i:=17) (m:=1) (by decide +kernel))).append ((Grid.verified0.2.slice (i:=385) (m:=1) (by decide +kernel)).append (Grid.verified512.2.pullFull 4 0x20d8783c1)))
private def q87xRead22 : Source := ((Grid.page0.price.pull 3 0x543f0d8).append 3 (Grid.page512.price.pull 4 0x84c2c160))
private theorem q87xRead22Ok : q87xRead22.Valid 7 Sample.U :=
  ((Grid.verified0.2.pullFull 3 0x543f0d8).append (Grid.verified512.2.pullFull 4 0x84c2c160))
private def q87xRead23 : Source := ((Grid.page0.price.pull 3 0x547f2d9).append 3 (Grid.page512.price.pull 4 0x8cc6c361))
private theorem q87xRead23Ok : q87xRead23.Valid 7 Sample.U :=
  ((Grid.verified0.2.pullFull 3 0x547f2d9).append (Grid.verified512.2.pullFull 4 0x8cc6c361))
private def q87xRead24 : Source := (Grid.page0.discount.pull 7 0x14180a0500c0c02)
private theorem q87xRead24Ok : q87xRead24.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x14180a0500c0c02)
private def q87xRead25 : Source := (Grid.page0.discount.pull 7 0xc0e06030040601)
private theorem q87xRead25Ok : q87xRead25.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0xc0e06030040601)
private def q87xRead26 : Source := (Grid.page0.discount.pull 7 0x8c7a391a09c6839)
private theorem q87xRead26Ok : q87xRead26.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x8c7a391a09c6839)
private def q87xRead27 : Source := (Grid.page0.discount.pull 7 0xd8ae4c230d8984c)
private theorem q87xRead27Ok : q87xRead27.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0xd8ae4c230d8984c)
private def q87xRead28 : Source := (Grid.page0.discount.pull 7 0x98883f1d0a4703a)
private theorem q87xRead28Ok : q87xRead28.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x98883f1d0a4703a)
private def q87xRead29 : Source := (Grid.page0.discount.pull 7 0xecc456280e4a44e)
private theorem q87xRead29Ok : q87xRead29.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0xecc456280e4a44e)
def q87xInput : Cubes := ⟨⟨⟨packedWord(7,38,288230427691319296,0x1200000000900000000240000000090000000006000000004800000000000000000),true⟩,⟨packedWord(7,38,288230440576221184,0x15000000009c00000002d00000000b4000000009000000004800000000000000000),true⟩⟩,⟨⟨packedWord(7,0,288230452018014060,0x0),true⟩,⟨packedWord(7,0,288230469610200105,0x0),true⟩⟩,⟨⟨packedWord(7,37,288230513590665216,0x30000000014000000008000000001000000002000000001400000000),true⟩,⟨packedWord(7,37,288230547950403584,0x30000000010000000006000000000000000002000000001000000000),true⟩⟩,⟨⟨packedWord(7,38,288230410511450112,0x1800000000800000000200000000080000000008000000004000000000000000000),true⟩,⟨packedWord(7,38,288230444871188480,0x3000000000800000000200000000080000000010000000004000000000000000000),true⟩⟩⟩
def q87xLeaf : LeafData := ⟨⟨⟨q87xRead1,q87xRead2⟩,⟨⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨q87xRead3,q87xRead4⟩⟩,⟨⟨packedWord(7,38,288230378567630848,0x1050000000820000000208000000082000000005700000004140000000000000000),true⟩,⟨q87xRead5,q87xRead6⟩⟩,⟨packedWord(7,0,288243311582626750,0x0),packedWord(7,0,288246311102839047,0x0)⟩,⟨q87xRead7,q87xRead8⟩,⟨⟨q87xRead9,⟨q87xRead10,q87xRead11⟩⟩,⟨q87xRead12,⟨q87xRead13,q87xRead14⟩⟩⟩,⟨q87xRead15,q87xRead16⟩,⟨q87xRead17,q87xRead18⟩,⟨⟨packedWord(7,44,288233449022409941,0x183dd26a88f04a75601fca002c853d0fc000000000003ab15e0d97d2093b1081138edce5aa45f),packedWord(7,44,288234186448673273,0x1dd27eda094011d9ea0437005db1f95fb000000000005cfa99a1cf021f4e8ab825eb8050659cb)⟩,⟨packedWord(7,39,288236935318611316,0xe37d3769eb3cc51fb056995100660d5267653aa568c206959a70f65adb8000000000),packedWord(7,40,288238521185476247,0x50ea953aec8bbb98e47ca23a2ce9cea3371344412491d654b0421a9526590000000000)⟩,⟨packedWord(7,42,288234774198222848,0x266666666660000000000092492492493b13b13b13a6666666666249249249249249249249),packedWord(7,42,288235402490581578,0x36db6db6db6000000000005a05a05a0530c30c30c328a28a28a2830c30c30c305a05a05a05)⟩,⟨packedWord(7,0,288230376151711744,0x0),true⟩,⟨packedWord(7,37,288230683473394672,0xdca025e8ec25b8d1c052b26503d26ec20000000001a38195b7ad1c052b26),true⟩⟩⟩,⟨⟨q87xRead19,none⟩,⟨⟨q87xRead20,q87xRead21⟩,⟨q87xRead22,q87xRead23⟩,q87xRead24,q87xRead25,⟨packedWord(7,44,288235638612307960,0x2d62e6d5be9078dd3c39d70000000000000000000000663677e135737b6d312c38cc90df23dae),packedWord(7,44,288236807139440889,0x331b3a804050000000000000000000000000000000008e10ecc8dc5331b3a80405ffd009b3198)⟩,⟨packedWord(7,34,288231196423103717,0xc1a487e38552c1e2a154b078a8552c1e282f3ff9d5306921f8c00000000),packedWord(7,34,288231196423226108,0xc1a48baf8552c481e154b12078552c481c2f3ffac2306922ebc00000000)⟩,⟨packedWord(7,34,288231196781932394,0x10e0ec2aaa3b94a3132bf4ebdecafd3af785aa4653a36caed47000000000),packedWord(7,34,288231196782054892,0x10e0ec7f6a3b94d6ab2bf4fbe3cafd3ef8c5aa4670136caee5a000000000)⟩⟩,⟨⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,⟨packedWord(7,33,288231452784884596,0x7e2aec17000000000a7589f357dac6a59fe2aec1714eb13e6aa7589f35),packedWord(7,33,288231459314353399,0x6783e8cfc0000000044a4b04544b76462562bad9a112dd918844a4b045),packedWord(7,33,288231456172342205,0x72ee502c8000000007251909b5f60e0b5e94a69a593107baee7251909b),packedWord(7,33,288231456172342206,0x72ee502c8000000007251909b5f60e0b5e94a69a593107baee7251909b)⟩,⟨packedWord(7,35,288230539642029976,0x957465e02648ceec3cc919dd8799233bb0e31026c5712ae8cbc0000000000),packedWord(7,35,288230541279773590,0xb07f7e8f29f9cf498e1a531ac7c34a6358e4a6be079d2d57d36f000000000),packedWord(7,35,288230540459219749,0xa2e6139f681ec3945570229039ae04520723da3a6f8d2c2005e5000000000),packedWord(7,35,288230540459219750,0xa2e6139f681ec3945570229039ae04520723da3a6f8d2c2005e5000000000)⟩,⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,⟨packedWord(7,36,288231285791717510,0xcf8daf5d504243340a4e8bd808474fc6d4e5ba9e2ef232834252b2000000000),packedWord(7,37,288231298897442870,0x404fe193945431d5bb45b745d78a40b845f37b06516da809dd617dec000000000),packedWord(7,36,288231292333484896,0xe8538296217155016c555a446377b92fa96abe38a25453b4c4722c000000000),packedWord(7,36,288231292333484897,0xe8538296217155016c555a446377b92fa96abe38a25453b4c4722c000000000)⟩⟩,⟨packedWord(7,34,288231196423103717,0xc1a487e38552c1e2a154b078a8552c1e282f3ff9d5306921f8c00000000),packedWord(7,34,288231196782054892,0x10e0ec7f6a3b94d6ab2bf4fbe3cafd3ef8c5aa4670136caee5a000000000),packedWord(7,34,288231196593096214,0xe66e0c719437cdd1a9a27823ba689e08ec435d6d0e339e23c8400000000),packedWord(7,34,288231196593096215,0xe66e0c719437cdd1a9a27823ba689e08ec435d6d0e339e23c8400000000)⟩,⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,⟨⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q87xLeafValid : q87xLeaf.Valid 7 := ⟨⟨⟨q87xRead1Ok,q87xRead2Ok⟩,⟨q87xRead3Ok,q87xRead4Ok⟩,⟨q87xRead5Ok,q87xRead6Ok⟩,⟨q87xRead7Ok,q87xRead8Ok⟩,⟨⟨q87xRead9Ok,⟨q87xRead10Ok,q87xRead11Ok⟩⟩,⟨q87xRead12Ok,⟨q87xRead13Ok,q87xRead14Ok⟩⟩⟩,⟨q87xRead15Ok,q87xRead16Ok⟩,⟨q87xRead17Ok,q87xRead18Ok⟩⟩,⟨⟨q87xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q87xRead20Ok,q87xRead21Ok⟩,⟨q87xRead22Ok,q87xRead23Ok⟩,q87xRead24Ok,q87xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q87xPay : BasicRead := ⟨⟨q87xRead26,q87xRead27⟩,⟨q87xRead28,q87xRead29⟩,(.right ⟨packedWord(7,35,288231450593580074,0x8b8268c726bc236140000000000000000003c650acae664fcc6ab45df93ae),packedWord(7,36,288231489809965951,0x473e06fc56e9239ac4d393b0161d393b016136594865c161416d6e000000000)⟩ ⟨⟨packedWord(7,34,288231196423103717,0xc1a487e38552c1e2a154b078a8552c1e282f3ff9d5306921f8c00000000),packedWord(7,34,288231196782054892,0x10e0ec7f6a3b94d6ab2bf4fbe3cafd3ef8c5aa4670136caee5a000000000)⟩,⟨packedWord(7,36,288231363803506864,0x8e17e9fb00000000002123ef9903a23c869088b54034330578f158237097f5b),packedWord(7,36,288231383195128790,0x89f8641f3023310e1e25132ff2e3b12be7e86c5d5dea2241bb8307000000000)⟩⟩),⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩⟩
theorem q87xPayValid : q87xPay.Valid 7 := ⟨⟨q87xRead26Ok,q87xRead27Ok⟩,⟨q87xRead28Ok,q87xRead29Ok⟩⟩
theorem q87xCheck : Mixed.ExactPayment.tiny q87xLeaf 7 pMidSeven .small q87xInput q87xPay = true := by decide +kernel
theorem q87xDone  : Solved pMidSeven .small 1 7 q87xInput := Mixed.ExactPayment.tiny_sound q87xLeafValid q87xPayValid q87xCheck
end FreeOrder.FullInfo.Packed.GenSevenSmall
