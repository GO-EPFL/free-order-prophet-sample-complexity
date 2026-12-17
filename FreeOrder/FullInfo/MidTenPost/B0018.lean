import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q18xRead1 : Source := (((Grid.page9728.discount.slice 256 1).append 1 (Grid.page10752.discount.slice 0 1)).append 2 (Grid.page11264.discount.slice 256 1))
private theorem q18xRead1Ok : q18xRead1.Valid 3 Sample.v :=
  (((Grid.verified9728.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q18xRead2 : Source := (((Grid.page10752.discount.slice 0 1).append 1 (Grid.page11264.discount.slice 256 1)).append 2 (Grid.page12288.discount.slice 0 1))
private theorem q18xRead2Ok : q18xRead2.Valid 3 Sample.v :=
  (((Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q18xRead3 : Source := (Grid.page0.discount.pull 3 0x4b25122)
private theorem q18xRead3Ok : q18xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x4b25122)
private def q18xRead4 : Source := (Grid.page0.discount.pull 3 0x4b65323)
private theorem q18xRead4Ok : q18xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x4b65323)
private def q18xRead5 : Source := (Grid.page3072.discount.pull 3 0x2ed5693)
private theorem q18xRead5Ok : q18xRead5.Valid 3 Sample.v :=
  (Grid.verified3072.1.pullFull 3 0x2ed5693)
private def q18xRead6 : Source := (Grid.page3072.discount.pull 3 0x2f15894)
private theorem q18xRead6Ok : q18xRead6.Valid 3 Sample.v :=
  (Grid.verified3072.1.pullFull 3 0x2f15894)
private def q18xRead7 : Source := (((Grid.page7168.discount.slice 473 1).append 1 (Grid.page8192.discount.slice 217 1)).append 2 (Grid.page8704.discount.slice 473 1))
private theorem q18xRead7Ok : q18xRead7.Valid 3 Sample.v :=
  (((Grid.verified7168.1.slice (i:=473) (m:=1) (by decide +kernel)).append (Grid.verified8192.1.slice (i:=217) (m:=1) (by decide +kernel))).append (Grid.verified8704.1.slice (i:=473) (m:=1) (by decide +kernel)))
private def q18xRead8 : Source := (((Grid.page9216.discount.slice 429 1).append 1 (Grid.page10240.discount.slice 173 1)).append 2 (Grid.page10752.discount.slice 429 1))
private theorem q18xRead8Ok : q18xRead8.Valid 3 Sample.v :=
  (((Grid.verified9216.1.slice (i:=429) (m:=1) (by decide +kernel)).append (Grid.verified10240.1.slice (i:=173) (m:=1) (by decide +kernel))).append (Grid.verified10752.1.slice (i:=429) (m:=1) (by decide +kernel)))
private def q18xRead9 : Source := (Grid.aux1024.phi.pull 3 0x148a452)
private theorem q18xRead9Ok : q18xRead9.Valid 3 Sample.phi :=
  (Grid.certified1024.phi.short 3 0x148a452 (by decide +kernel))
private def q18xRead10 : Source := (Grid.aux1024.dphi.pull 3 0x148a452)
private theorem q18xRead10Ok : q18xRead10.Valid 3 Sample.dphi :=
  (Grid.certified1024.dphi.short 3 0x148a452 (by decide +kernel))
private def q18xRead11 : Source := (Grid.aux1024.dphi.pull 3 0x14ca653)
private theorem q18xRead11Ok : q18xRead11.Valid 3 Sample.dphi :=
  (Grid.certified1024.dphi.short 3 0x14ca653 (by decide +kernel))
private def q18xRead12 : Source := (Grid.aux2304.phi.pull 3 0x984c26)
private theorem q18xRead12Ok : q18xRead12.Valid 3 Sample.phi :=
  (Grid.certified2304.phi.short 3 0x984c26 (by decide +kernel))
private def q18xRead13 : Source := (Grid.aux2304.dphi.pull 3 0x984c26)
private theorem q18xRead13Ok : q18xRead13.Valid 3 Sample.dphi :=
  (Grid.certified2304.dphi.short 3 0x984c26 (by decide +kernel))
private def q18xRead14 : Source := (Grid.aux2304.dphi.pull 3 0x9c4e27)
private theorem q18xRead14Ok : q18xRead14.Valid 3 Sample.dphi :=
  (Grid.certified2304.dphi.short 3 0x9c4e27 (by decide +kernel))
private def q18xRead15 : Source := (Grid.aux1024.sinc.pull 3 0x148a452)
private theorem q18xRead15Ok : q18xRead15.Valid 3 Sample.sinc :=
  (Grid.certified1024.sinc.short 3 0x148a452 (by decide +kernel))
private def q18xRead16 : Source := (Grid.aux2304.sinc.pull 3 0x9c4e27)
private theorem q18xRead16Ok : q18xRead16.Valid 3 Sample.sinc :=
  (Grid.certified2304.sinc.short 3 0x9c4e27 (by decide +kernel))
private def q18xRead17 : Source := (Grid.aux1024.th.pull 3 0x148a452)
private theorem q18xRead17Ok : q18xRead17.Valid 3 Sample.th :=
  (Grid.certified1024.th.short 3 0x148a452 (by decide +kernel))
private def q18xRead18 : Source := (Grid.aux2304.th.pull 3 0x9c4e27)
private theorem q18xRead18Ok : q18xRead18.Valid 3 Sample.th :=
  (Grid.certified2304.th.short 3 0x9c4e27 (by decide +kernel))
private def q18xRead19 : Source := (((Grid.page10240.discount.slice 128 1).append 1 (Grid.page10752.discount.slice 384 1)).append 2 (Grid.page11776.discount.slice 128 1))
private theorem q18xRead19Ok : q18xRead19.Valid 3 Sample.v :=
  (((Grid.verified10240.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified10752.1.slice (i:=384) (m:=1) (by decide +kernel))).append (Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q18xRead20 : Source := (Grid.aux1536.phi.pull 3 0x20d0683)
private theorem q18xRead20Ok : q18xRead20.Valid 3 Sample.phi :=
  (Grid.certified1536.phi.short 3 0x20d0683 (by decide +kernel))
private def q18xRead21 : Source := (Grid.aux1536.dphi.pull 3 0x20d0683)
private theorem q18xRead21Ok : q18xRead21.Valid 3 Sample.dphi :=
  (Grid.certified1536.dphi.short 3 0x20d0683 (by decide +kernel))
private def q18xRead22 : Source := (Grid.aux1536.dphi.pull 3 0x2110884)
private theorem q18xRead22Ok : q18xRead22.Valid 3 Sample.dphi :=
  (Grid.certified1536.dphi.short 3 0x2110884 (by decide +kernel))
private def q18xRead23 : Source := (((Grid.page9728.price.slice 256 1).append 1 (Grid.page10752.price.slice 0 1)).append 2 (Grid.page11264.price.slice 256 1))
private theorem q18xRead23Ok : q18xRead23.Valid 3 Sample.U :=
  (((Grid.verified9728.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified10752.2.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified11264.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q18xRead24 : Source := (((Grid.page10752.price.slice 1 1).append 1 (Grid.page11264.price.slice 257 1)).append 2 (Grid.page12288.price.slice 1 1))
private theorem q18xRead24Ok : q18xRead24.Valid 3 Sample.U :=
  (((Grid.verified10752.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified11264.2.slice (i:=257) (m:=1) (by decide +kernel))).append (Grid.verified12288.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q18xRead25 : Source := (((Grid.page10240.price.slice 128 1).append 1 (Grid.page10752.price.slice 384 1)).append 2 (Grid.page11776.price.slice 128 1))
private theorem q18xRead25Ok : q18xRead25.Valid 3 Sample.U :=
  (((Grid.verified10240.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified10752.2.slice (i:=384) (m:=1) (by decide +kernel))).append (Grid.verified11776.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q18xRead26 : Source := (((Grid.page10240.price.slice 129 1).append 1 (Grid.page10752.price.slice 385 1)).append 2 (Grid.page11776.price.slice 129 1))
private theorem q18xRead26Ok : q18xRead26.Valid 3 Sample.U :=
  (((Grid.verified10240.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified10752.2.slice (i:=385) (m:=1) (by decide +kernel))).append (Grid.verified11776.2.slice (i:=129) (m:=1) (by decide +kernel)))
private def q18xRead27 : Source := ((Grid.page1024.discount.pull 2 0x3774e).append 2 (Grid.page1536.discount.slice 38 1))
private theorem q18xRead27Ok : q18xRead27.Valid 3 Sample.v :=
  ((Grid.verified1024.1.pullFull 2 0x3774e).append (Grid.verified1536.1.slice (i:=38) (m:=1) (by decide +kernel)))
private def q18xRead28 : Source := (Grid.page512.discount.pull 3 0x124863c)
private theorem q18xRead28Ok : q18xRead28.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x124863c)
private def q18xRead29 : Source := (Grid.aux1536.psi.pull 3 0x20d0683)
private theorem q18xRead29Ok : q18xRead29.Valid 3 Sample.psi :=
  (Grid.certified1536.psi.short 3 0x20d0683 (by decide +kernel))
private def q18xRead30 : Source := (Grid.aux1536.psi.pull 3 0x2110884)
private theorem q18xRead30Ok : q18xRead30.Valid 3 Sample.psi :=
  (Grid.certified1536.psi.short 3 0x2110884 (by decide +kernel))
private def q18xRead31 : Source := (Grid.aux1024.psi.pull 3 0x148a452)
private theorem q18xRead31Ok : q18xRead31.Valid 3 Sample.psi :=
  (Grid.certified1024.psi.short 3 0x148a452 (by decide +kernel))
private def q18xRead32 : Source := (Grid.aux2304.psi.pull 3 0x9c4e27)
private theorem q18xRead32Ok : q18xRead32.Valid 3 Sample.psi :=
  (Grid.certified2304.psi.short 3 0x9c4e27 (by decide +kernel))
private def q18xRead33 : Source := (Grid.page1024.discount.pull 3 0x148a452)
private theorem q18xRead33Ok : q18xRead33.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x148a452)
private def q18xRead34 : Source := (Grid.page2048.discount.pull 3 0x49a4d26)
private theorem q18xRead34Ok : q18xRead34.Valid 3 Sample.v :=
  (Grid.verified2048.1.pullFull 3 0x49a4d26)
private def q18xRead35 : Source := ((Grid.page1536.discount.pull 2 0x3efbc).append 2 (Grid.page2048.discount.slice 49 1))
private theorem q18xRead35Ok : q18xRead35.Valid 3 Sample.v :=
  ((Grid.verified1536.1.pullFull 2 0x3efbc).append (Grid.verified2048.1.slice (i:=49) (m:=1) (by decide +kernel)))
private def q18xRead36 : Source := (Grid.page3584.discount.pull 3 0x73ec2f0)
private theorem q18xRead36Ok : q18xRead36.Valid 3 Sample.v :=
  (Grid.verified3584.1.pullFull 3 0x73ec2f0)
def q18xInput : Cubes := ⟨⟨⟨packedWord(3,39,288233056211304448,0x180000000018000000000000000000),true⟩,⟨packedWord(3,39,288233262369734656,0x180000000018000000000000000000),true⟩⟩,⟨⟨packedWord(3,0,288230530083339632,0x0),true⟩,⟨packedWord(3,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(3,0,288232497822414560,0x0),true⟩,⟨packedWord(3,0,288233519981489600,0x0),true⟩⟩,⟨⟨packedWord(3,0,288231475663339520,0x0),true⟩,⟨packedWord(3,36,288231533150410569,0xb30b0fb9eb30b0fb9e000000000),true⟩⟩⟩
def q18xLeaf : LeafData := ⟨⟨⟨q18xRead1,q18xRead2⟩,⟨⟨packedWord(3,32,288230453997993984,0xa00000006000000000000000),true⟩,⟨q18xRead3,q18xRead4⟩⟩,⟨⟨packedWord(3,34,288231240245444608,0x28000000060000000000000000),true⟩,⟨q18xRead5,q18xRead6⟩⟩,⟨packedWord(3,0,288235873709850604,0x0),packedWord(3,0,288238229806195891,0x0)⟩,⟨q18xRead7,q18xRead8⟩,⟨⟨q18xRead9,⟨q18xRead10,q18xRead11⟩⟩,⟨q18xRead12,⟨q18xRead13,q18xRead14⟩⟩⟩,⟨q18xRead15,q18xRead16⟩,⟨q18xRead17,q18xRead18⟩,⟨⟨packedWord(3,33,288231480361573886,0x1006a784d3ba4dfcd),packedWord(3,34,288231488251081824,0x56c5ceef75aa585fe)⟩,⟨packedWord(3,37,288232831758720104,0x6b7ee74de1cfce00b0c000000000),packedWord(3,37,288234076042617016,0x6b09edabf5d27af0ee6000000000)⟩,⟨packedWord(3,0,288230760690921891,0x0),packedWord(3,0,288230945950699877,0x0)⟩,⟨packedWord(3,33,288231401616934087,0x13fa24e838a9ac784),true⟩,⟨packedWord(3,0,288231686843718516,0x0),true⟩⟩⟩,⟨⟨q18xRead19,(some ⟨⟨q18xRead20,⟨q18xRead21,q18xRead22⟩⟩,⟨q18xRead10,q18xRead14⟩,⟨⟨q18xRead9,⟨q18xRead10,q18xRead11⟩⟩,⟨q18xRead12,⟨q18xRead13,q18xRead14⟩⟩⟩⟩)⟩,⟨⟨q18xRead23,q18xRead24⟩,⟨q18xRead25,q18xRead26⟩,q18xRead27,q18xRead28,⟨packedWord(3,35,288231533273016047,0x178b3220ee945dd904),packedWord(3,36,288231545912965981,0x3a2f797858278cc8f1)⟩,⟨packedWord(3,38,288232089174843021,0x31ed1a2b1063c0e82534000000000),packedWord(3,38,288232089175376797,0x31ed1c55bd63c0ec58c8000000000)⟩,⟨packedWord(3,38,288232196284434852,0x31bb85598663f380a340000000000),packedWord(3,38,288232196285037465,0x31bb87a26f63f3851a5c000000000)⟩⟩,⟨⟨packedWord(3,0,288230760690921891,0x0),packedWord(3,0,288230945950699877,0x0),packedWord(3,0,288230835339142854,0x0),packedWord(3,0,288230835339142855,0x0)⟩,⟨packedWord(3,0,288231075649194822,0x0),packedWord(3,0,288231241806140448,0x0),packedWord(3,0,288231157576375798,0x0),packedWord(3,0,288231157576375799,0x0)⟩,⟨packedWord(3,37,288231097486262601,0x50f6e7348d4fc9afe22000000000),packedWord(3,37,288231142554955732,0x4ab2d3bdf537ed89aa4000000000),packedWord(3,37,288231120394020773,0x4de8269efd443d0c6e8000000000),packedWord(3,37,288231120394020774,0x4de8269efd443d0c6e8000000000)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,36,288231255871820127,0xda853e9cf73f7f4953000000000),packedWord(3,36,288231340819010087,0x8f5110c9b4cf727270000000000),packedWord(3,36,288231299720641938,0xb53bbd7d360c6cd96d000000000),packedWord(3,36,288231299720641939,0xb53bbd7d360c6cd96d000000000)⟩⟩,⟨packedWord(3,38,288232089174843021,0x31ed1a2b1063c0e82534000000000),packedWord(3,38,288232196285037465,0x31bb87a26f63f3851a5c000000000),packedWord(3,38,288232142624106848,0x31e6fd3685640000d78c000000000),packedWord(3,38,288232142624106849,0x31e6fd3685640000d78c000000000)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨⟨packedWord(3,0,288235873709850604,0x0),packedWord(3,0,288238229806195891,0x0),packedWord(3,0,288236843867169247,0x0),packedWord(3,0,288236843867169248,0x0)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q18xRead29,q18xRead30⟩,⟨q18xRead10,q18xRead14⟩,⟨⟨q18xRead9,⟨q18xRead10,q18xRead11⟩⟩,⟨q18xRead12,⟨q18xRead13,q18xRead14⟩⟩⟩,⟨q18xRead31,q18xRead32⟩,⟨packedWord(3,0,288231191082106489,0x0),packedWord(3,0,288231333825281875,0x0)⟩⟩,⟨packedWord(3,38,288231907612754908,0x3149c00de561859d5ddc000000000),packedWord(3,38,288232157636111185,0x31c787d70163d2559508000000000),packedWord(3,38,288232023189976643,0x31c0320ba663093aa84c000000000),packedWord(3,38,288232023189976644,0x31c0320ba663093aa84c000000000)⟩⟩)⟩
theorem q18xLeafValid : q18xLeaf.Valid 3 := ⟨⟨⟨q18xRead1Ok,q18xRead2Ok⟩,⟨q18xRead3Ok,q18xRead4Ok⟩,⟨q18xRead5Ok,q18xRead6Ok⟩,⟨q18xRead7Ok,q18xRead8Ok⟩,⟨⟨q18xRead9Ok,⟨q18xRead10Ok,q18xRead11Ok⟩⟩,⟨q18xRead12Ok,⟨q18xRead13Ok,q18xRead14Ok⟩⟩⟩,⟨q18xRead15Ok,q18xRead16Ok⟩,⟨q18xRead17Ok,q18xRead18Ok⟩⟩,⟨⟨q18xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q18xRead20Ok,⟨q18xRead21Ok,q18xRead22Ok⟩⟩,⟨q18xRead10Ok,q18xRead14Ok⟩,⟨⟨q18xRead9Ok,⟨q18xRead10Ok,q18xRead11Ok⟩⟩,⟨q18xRead12Ok,⟨q18xRead13Ok,q18xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q18xRead23Ok,q18xRead24Ok⟩,⟨q18xRead25Ok,q18xRead26Ok⟩,q18xRead27Ok,q18xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q18xRead29Ok,q18xRead30Ok⟩,⟨q18xRead10Ok,q18xRead14Ok⟩,⟨⟨q18xRead9Ok,⟨q18xRead10Ok,q18xRead11Ok⟩⟩,⟨q18xRead12Ok,⟨q18xRead13Ok,q18xRead14Ok⟩⟩⟩,⟨q18xRead31Ok,q18xRead32Ok⟩⟩)⟩
def q18xPay : BasicRead := ⟨⟨q18xRead33,q18xRead34⟩,⟨q18xRead35,q18xRead36⟩,(.right ⟨packedWord(3,41,288233847391379743,0x405f04cfe90ed76e437ba0000000000),packedWord(3,41,288234791654274153,0x5028541778927c0654fda0000000000)⟩ ⟨⟨packedWord(3,38,288232089174843021,0x31ed1a2b1063c0e82534000000000),packedWord(3,38,288232196285037465,0x31bb87a26f63f3851a5c000000000)⟩,⟨packedWord(3,35,288230507848347907,0xfbd85ab0c44b22b3d),packedWord(3,36,288230659718484236,0x42d7b23cd8ef992fe2)⟩⟩),⟨packedWord(3,0,288232900717337350,0x0),packedWord(3,0,288232900717337351,0x0)⟩,⟨packedWord(3,43,288242959395508251,0x14d41236cbcd2e1a61b24b00000000000),packedWord(3,43,288242959395508252,0x14d41236cbcd2e1a61b24b00000000000)⟩⟩
theorem q18xPayValid : q18xPay.Valid 3 := ⟨⟨q18xRead33Ok,q18xRead34Ok⟩,⟨q18xRead35Ok,q18xRead36Ok⟩⟩
theorem q18xCheck : Mixed.LeafData.basic q18xLeaf 3 pMidTen .post q18xInput q18xPay = true := by decide +kernel
theorem q18xDone  : Solved pMidTen .post 1 3 q18xInput := Mixed.basic q18xLeafValid q18xPayValid q18xCheck
end FreeOrder.FullInfo.Packed.GenMidTenPost
