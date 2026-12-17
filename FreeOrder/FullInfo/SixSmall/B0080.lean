import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q80xRead1 : Source := (Grid.page0.discount.pull 8 0xc06024120c0301e0f0)
private theorem q80xRead1Ok : q80xRead1.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xc06024120c0301e0f0)
private def q80xRead2 : Source := ((Grid.page0.discount.pull 6 0x30180f03c24120).append 6 (Grid.page512.discount.pull 2 0x8040))
private theorem q80xRead2Ok : q80xRead2.Valid 8 Sample.v :=
  ((Grid.verified0.1.pullFull 6 0x30180f03c24120).append (Grid.verified512.1.pullFull 2 0x8040))
private def q80xRead3 : Source := (Grid.page0.discount.pull 8 0x0)
private theorem q80xRead3Ok : q80xRead3.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x0)
private def q80xRead4 : Source := (Grid.page0.discount.pull 8 0x8040201008040201)
private theorem q80xRead4Ok : q80xRead4.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x8040201008040201)
private def q80xRead5 : Source := (Grid.page0.discount.pull 8 0x6e37106836e0a8ac56)
private theorem q80xRead5Ok : q80xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x6e37106836e0a8ac56)
private def q80xRead6 : Source := (Grid.page0.discount.pull 8 0x6eb7508846e8acae57)
private theorem q80xRead6Ok : q80xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x6eb7508846e8acae57)
private def q80xRead7 : Source := (Grid.page0.discount.pull 8 0x984d17cd09c95948a9)
private theorem q80xRead7Ok : q80xRead7.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x984d17cd09c95948a9)
private def q80xRead8 : Source := ((Grid.page0.discount.pull 6 0x27340d4289ceeb).append 6 (Grid.page512.discount.pull 2 0x807))
private theorem q80xRead8Ok : q80xRead8.Valid 8 Sample.v :=
  ((Grid.verified0.1.pullFull 6 0x27340d4289ceeb).append (Grid.verified512.1.pullFull 2 0x807))
private def q80xRead9 : Source := (Grid.aux0.phi.pull 8 0x1d8e08c3f1b9347034)
private theorem q80xRead9Ok : q80xRead9.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x1d8e08c3f1b9347034 (by decide +kernel))
private def q80xRead10 : Source := (Grid.aux0.dphi.pull 8 0x1d8e08c3f1b9347034)
private theorem q80xRead10Ok : q80xRead10.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x1d8e08c3f1b9347034 (by decide +kernel))
private def q80xRead11 : Source := (Grid.aux0.dphi.pull 8 0x1e0e48e401c1387235)
private theorem q80xRead11Ok : q80xRead11.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x1e0e48e401c1387235 (by decide +kernel))
private def q80xRead12 : Source := (Grid.aux0.phi.pull 8 0x2792cc24f231a49646)
private theorem q80xRead12Ok : q80xRead12.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x2792cc24f231a49646 (by decide +kernel))
private def q80xRead13 : Source := (Grid.aux0.dphi.pull 8 0x2792cc24f231a49646)
private theorem q80xRead13Ok : q80xRead13.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x2792cc24f231a49646 (by decide +kernel))
private def q80xRead14 : Source := (Grid.aux0.dphi.pull 8 0x28130c450239a89847)
private theorem q80xRead14Ok : q80xRead14.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x28130c450239a89847 (by decide +kernel))
private def q80xRead15 : Source := (Grid.aux0.sinc.pull 8 0x1d8e08c3f1b9347034)
private theorem q80xRead15Ok : q80xRead15.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x1d8e08c3f1b9347034 (by decide +kernel))
private def q80xRead16 : Source := (Grid.aux0.sinc.pull 8 0x28130c450239a89847)
private theorem q80xRead16Ok : q80xRead16.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x28130c450239a89847 (by decide +kernel))
private def q80xRead17 : Source := (Grid.aux0.th.pull 8 0x1d8e08c3f1b9347034)
private theorem q80xRead17Ok : q80xRead17.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x1d8e08c3f1b9347034 (by decide +kernel))
private def q80xRead18 : Source := (Grid.aux0.th.pull 8 0x28130c450239a89847)
private theorem q80xRead18Ok : q80xRead18.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x28130c450239a89847 (by decide +kernel))
private def q80xRead19 : Source := (Grid.page0.discount.pull 8 0xf0782a150d83621108)
private theorem q80xRead19Ok : q80xRead19.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xf0782a150d83621108)
private def q80xRead20 : Source := (Grid.aux0.phi.pull 8 0x22904a6471f16c823d)
private theorem q80xRead20Ok : q80xRead20.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x22904a6471f16c823d (by decide +kernel))
private def q80xRead21 : Source := (Grid.aux0.dphi.pull 8 0x22904a6471f16c823d)
private theorem q80xRead21Ok : q80xRead21.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x22904a6471f16c823d (by decide +kernel))
private def q80xRead22 : Source := (Grid.aux0.dphi.pull 8 0x23108a8481f970843e)
private theorem q80xRead22Ok : q80xRead22.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x23108a8481f970843e (by decide +kernel))
private def q80xRead23 : Source := (Grid.page0.price.pull 8 0xc06024120c0301e0f0)
private theorem q80xRead23Ok : q80xRead23.Valid 8 Sample.U :=
  (Grid.verified0.2.pullFull 8 0xc06024120c0301e0f0)
private def q80xRead24 : Source := ((Grid.page0.price.pull 6 0x30381f0bc64321).append 6 (Grid.page512.price.pull 2 0x8241))
private theorem q80xRead24Ok : q80xRead24.Valid 8 Sample.U :=
  ((Grid.verified0.2.pullFull 6 0x30381f0bc64321).append (Grid.verified512.2.pullFull 2 0x8241))
private def q80xRead25 : Source := (Grid.page0.price.pull 8 0xf0782a150d83621108)
private theorem q80xRead25Ok : q80xRead25.Valid 8 Sample.U :=
  (Grid.verified0.2.pullFull 8 0xf0782a150d83621108)
private def q80xRead26 : Source := (Grid.page0.price.pull 8 0xf0f86a351d8b661309)
private theorem q80xRead26Ok : q80xRead26.Valid 8 Sample.U :=
  (Grid.verified0.2.pullFull 8 0xf0f86a351d8b661309)
private def q80xRead27 : Source := (Grid.page0.discount.pull 8 0x28140a030200c0603)
private theorem q80xRead27Ok : q80xRead27.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x28140a030200c0603)
private def q80xRead28 : Source := (Grid.page0.discount.pull 8 0x10080601010040201)
private theorem q80xRead28Ok : q80xRead28.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x10080601010040201)
private def q80xRead29 : Source := (Grid.aux0.psi.pull 8 0x22904a6471f16c823d)
private theorem q80xRead29Ok : q80xRead29.Valid 8 Sample.psi :=
  (Grid.certified0.psi.short 8 0x22904a6471f16c823d (by decide +kernel))
private def q80xRead30 : Source := (Grid.aux0.psi.pull 8 0x23108a8481f970843e)
private theorem q80xRead30Ok : q80xRead30.Valid 8 Sample.psi :=
  (Grid.certified0.psi.short 8 0x23108a8481f970843e (by decide +kernel))
private def q80xRead31 : Source := (Grid.aux0.psi.pull 8 0x1d8e08c3f1b9347034)
private theorem q80xRead31Ok : q80xRead31.Valid 8 Sample.psi :=
  (Grid.certified0.psi.short 8 0x1d8e08c3f1b9347034 (by decide +kernel))
private def q80xRead32 : Source := (Grid.aux0.psi.pull 8 0x28130c450239a89847)
private theorem q80xRead32Ok : q80xRead32.Valid 8 Sample.psi :=
  (Grid.certified0.psi.short 8 0x28130c450239a89847 (by decide +kernel))
private def q80xRead33 : Source := (Grid.page0.discount.pull 8 0x1d8e08c3f1b9347034)
private theorem q80xRead33Ok : q80xRead33.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x1d8e08c3f1b9347034)
private def q80xRead34 : Source := (Grid.page0.discount.pull 8 0x2792cc24f231a49646)
private theorem q80xRead34Ok : q80xRead34.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x2792cc24f231a49646)
private def q80xRead35 : Source := (Grid.page0.discount.pull 8 0x24910ae4921174863f)
private theorem q80xRead35Ok : q80xRead35.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x24910ae4921174863f)
private def q80xRead36 : Source := (Grid.page0.discount.pull 8 0x1e8e4903f1c9347035)
private theorem q80xRead36Ok : q80xRead36.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x1e8e4903f1c9347035)
private def q80xRead37 : Source := (Grid.page0.discount.pull 8 0x2a13ccc52259b09c49)
private theorem q80xRead37Ok : q80xRead37.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x2a13ccc52259b09c49)
private def q80xRead38 : Source := (Grid.page0.discount.pull 8 0x22904a6471f16c823d)
private theorem q80xRead38Ok : q80xRead38.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x22904a6471f16c823d)
def q80xInput : Cubes := ⟨⟨⟨packedWord(8,36,288230427691319296,0xc00000000c00000000600000000600000000c00000000000000000300000000300000000),true⟩,⟨packedWord(8,37,288230440576221184,0xa8000000054000000012000000009000000007800000000000000000600000000300000000),true⟩⟩,⟨⟨packedWord(8,33,288230436624851271,0x1cac08313e56041898000000000000000000000000),true⟩,⟨packedWord(8,0,288230452018014061,0x0),true⟩⟩,⟨⟨packedWord(8,38,288230616669880320,0x3000000000800000000600000000080000000000000000020000000002000000000400000000),true⟩,⟨packedWord(8,38,288230651029618688,0x2000000000400000000600000000080000000000000000020000000001000000000000000000),true⟩⟩,⟨⟨packedWord(8,36,288230410511450112,0x800000000800000000800000000000000000800000000000000000000000000000000000),true⟩,⟨packedWord(8,36,288230444871188480,0x800000000800000000800000000000000000800000000000000000000000000000000000),true⟩⟩⟩
def q80xLeaf : LeafData := ⟨⟨⟨q80xRead1,q80xRead2⟩,⟨⟨packedWord(8,0,288230376151711744,0x0),true⟩,⟨q80xRead3,q80xRead4⟩⟩,⟨⟨packedWord(8,36,288230387426000896,0xb20000000b20000000590000000590000000b200000000000000002c00000002c0000000),true⟩,⟨q80xRead5,q80xRead6⟩⟩,⟨packedWord(8,0,288246311102838836,0x0),packedWord(8,42,288248110210224290,0x8360d8363e60d8360d8f98360d8363e40000000000000000000020d8360d8f98360d8363e60d8360d8f9)⟩,⟨q80xRead7,q80xRead8⟩,⟨⟨q80xRead9,⟨q80xRead10,q80xRead11⟩⟩,⟨q80xRead12,⟨q80xRead13,q80xRead14⟩⟩⟩,⟨q80xRead15,q80xRead16⟩,⟨q80xRead17,q80xRead18⟩,⟨⟨packedWord(8,44,288235282182955459,0x6d7f7092500000000000294d3d4f2bb270d870737e0e15de93e7c8a49d6457574e31f0b45214c14a66ff9e),packedWord(8,45,288238126271450809,0x1837f9ceca805f7cba17288615809fb0c34821e0024100000000000450eacd8ae14bc0490d138a58d4adcd76e)⟩,⟨packedWord(8,38,288238427282693029,0xc5c9f783f32722217355eed98fba1bbaca73aecdc70e90cc0000000004776004b4d2dd64cc60),packedWord(8,41,288239589926613965,0xa43bacd158525d955759e1e245c01b400000000000d11ceaf3fb90cc23b329efa6031bfef8d2cb683f)⟩,⟨packedWord(8,41,288233308182719146,0x71c71c71c7464646464647c1f07c1f0e38e38e38eaaaaaaaaab0000000000232323232335555555556),packedWord(8,41,288233574730992547,0x6d84ca9c10c5d1745d17494f2094f231745d1745dd4c77b0353800000000022e8ba2e8bb5b8a15b8a2)⟩,⟨packedWord(8,0,288230376151711744,0x0),true⟩,⟨packedWord(8,37,288230764884856722,0x2bebe492c8b245e3989f3e51451257d74f264000000000515cce80f85922f1cc400004ba8c),true⟩⟩⟩,⟨⟨q80xRead19,(some ⟨⟨q80xRead20,⟨q80xRead21,q80xRead22⟩⟩,⟨q80xRead10,q80xRead14⟩,⟨⟨q80xRead9,⟨q80xRead10,q80xRead11⟩⟩,⟨q80xRead12,⟨q80xRead13,q80xRead14⟩⟩⟩⟩)⟩,⟨⟨q80xRead23,q80xRead24⟩,⟨q80xRead25,q80xRead26⟩,q80xRead27,q80xRead28,⟨packedWord(8,44,288238757537483745,0x38d3910b76e38d3910b76e16b96dc8a329f2df84e1c571af1fef51071af1fef510),packedWord(8,44,288242662620411634,0x38db8ef8fcc38db8ef8fcc00000000000aa9aabe339f665a6768e1b665a6768e1b)⟩,⟨packedWord(8,31,288231196423103717,0xe00f5595c01eab2979ffceaaf3ff9d5e00f559400000000ab1a3b51563476a),packedWord(8,31,288231196423226108,0xe00f59f9c01eb3f179ffd612f3ffac2e00f59f800000000ab1a3eb156347d6)⟩,⟨packedWord(8,33,288231196781932394,0x870761554383b0aa8b548ca745aa4653a5620a1c700000000033b9661019dcb308),packedWord(8,33,288231196782054892,0x870763fb4383b1fd8b548ce025aa467015620a37700000000033b9671419dcb38a)⟩⟩,⟨⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,34,288231447931049163,0x6558186f5d970a09821a399ec9956061bd876973a1c00000000765c282621da5ce87),packedWord(8,33,288231455261421570,0x88329807d1c9b0c88d95d27dcd7beeb00a98e26888000000028e4d86457e001f73),packedWord(8,33,288231451698805830,0xa7f086f76354e6144f376c7ff33ac215bdac3b2f90000000031aa730a3cae429a1),packedWord(8,33,288231451698805831,0xa7f086f76354e6144f376c7ff33ac215bdac3b2f90000000031aa730a3cae429a1)⟩,⟨packedWord(8,33,288230539642029976,0xc5a6be5d62d35f2e9881362b8c409b15cc5a6be5d000000000c33bf68c619dfb46),packedWord(8,34,288230541279773590,0xb07f7e8f2c1fdfa3c4a6be079d29af81e77d0ce73f400000000189aed8ec626bb63b),packedWord(8,34,288230540459219749,0x8947112c2251c44b03da3a6f8cf68e9be36fdc732140000000018812fbb06204beec),packedWord(8,34,288230540459219750,0x8947112c2251c44b03da3a6f8cf68e9be36fdc732140000000018812fbb06204beec)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,37,288231185909672736,0x7a2d229d2c66d70d3acaaf72c6dae4a9ad0519ff775021000000000205c4ff47d29f14cbaf),packedWord(8,37,288231206481206840,0x7560a98aec3f7c53600bef88475af34c5ee83a7d4457428000000001c9620817d0c65d5f03),packedWord(8,37,288231196123109760,0x780ba1fcc455598570cb53a937e4ec1b8575ea3f7be87c8000000001e809cc6451b66a2596),packedWord(8,37,288231196123109761,0x780ba1fcc455598570cb53a937e4ec1b8575ea3f7be87c8000000001e809cc6451b66a2596)⟩⟩,⟨packedWord(8,31,288231196423103717,0xe00f5595c01eab2979ffceaaf3ff9d5e00f559400000000ab1a3b51563476a),packedWord(8,33,288231196782054892,0x870763fb4383b1fd8b548ce025aa467015620a37700000000033b9671419dcb38a),packedWord(8,32,288231196593096214,0xb7839abbb7839abb435d6d0e435d6d0e8ca51e8b0000000017a304c217a304c2),packedWord(8,32,288231196593096215,0xb7839abbb7839abb435d6d0e435d6d0e8ca51e8b0000000017a304c217a304c2)⟩,⟨packedWord(8,41,288233448893822928,0x8e20a45de355c3d5e55a8a7182bd1ed0518ed6201cc9b9425218000000000264fcea0a9d725d37911d),packedWord(8,42,288233767747304104,0x4fe79d951fd84f30b55791b830f332d54efa026e8d8387b191f5000000000004d3b26e7c997e29e7b631),packedWord(8,41,288233601333601805,0x96dabd48f35b604c69318bfef65e7e7273c4abddae76b7f218f00000000002684fe6976f787bce7c55),packedWord(8,41,288233601333601806,0x96dabd48f35b604c69318bfef65e7e7273c4abddae76b7f218f00000000002684fe6976f787bce7c55)⟩,⟨⟨packedWord(8,0,288246311102838836,0x0),packedWord(8,42,288248110210224290,0x8360d8363e60d8360d8f98360d8363e40000000000000000000020d8360d8f98360d8363e60d8360d8f9),packedWord(8,40,288247162588777102,0xdca2a3c613dca2a3c613dca2a3c61300000000000000000000dca2a3c613dca2a3c613dca2a3c613),packedWord(8,40,288247162588777103,0xdca2a3c613dca2a3c613dca2a3c61300000000000000000000dca2a3c613dca2a3c613dca2a3c613)⟩,⟨packedWord(8,0,288231475663339520,0x0),packedWord(8,0,288231475663339520,0x0),packedWord(8,0,288231475663339520,0x0),packedWord(8,0,288231475663339520,0x0)⟩,packedWord(8,41,288233448893822928,0x8e20a45de355c3d5e55a8a7182bd1ed0518ed6201cc9b9425218000000000264fcea0a9d725d37911d),packedWord(8,42,288233767747304104,0x4fe79d951fd84f30b55791b830f332d54efa026e8d8387b191f5000000000004d3b26e7c997e29e7b631)⟩⟩,(some ⟨⟨⟨q80xRead29,q80xRead30⟩,⟨q80xRead10,q80xRead14⟩,⟨⟨q80xRead9,⟨q80xRead10,q80xRead11⟩⟩,⟨q80xRead12,⟨q80xRead13,q80xRead14⟩⟩⟩,⟨q80xRead31,q80xRead32⟩,⟨packedWord(8,33,288231461499744021,0x692f25d33d5e58e808c24dfd4d25e4ba68c4bdcbc000000001eaf2c7411897b978),packedWord(8,32,288231465302286804,0x8c03761da80a57da37fb2ffb6ef9d89cae280caa00000000a80a57dac4134c7e)⟩⟩,⟨packedWord(8,31,288231196069411297,0x92c9f8dd2c26d92d0ac27cf266d1ae8c687a02400000000b7a4e3917eabc74),packedWord(8,33,288231196502667478,0x85e78fde43699af64a9eff382572c983d5378aa340000000003759db4c1c9cb226),packedWord(8,32,288231196285982167,0xaa5ba513ac198b913b212c473ec673a5851007860000000019506c091a435ecf),packedWord(8,32,288231196285982168,0xaa5ba513ac198b913b212c473ec673a5851007860000000019506c091a435ecf)⟩⟩)⟩
theorem q80xLeafValid : q80xLeaf.Valid 8 := ⟨⟨⟨q80xRead1Ok,q80xRead2Ok⟩,⟨q80xRead3Ok,q80xRead4Ok⟩,⟨q80xRead5Ok,q80xRead6Ok⟩,⟨q80xRead7Ok,q80xRead8Ok⟩,⟨⟨q80xRead9Ok,⟨q80xRead10Ok,q80xRead11Ok⟩⟩,⟨q80xRead12Ok,⟨q80xRead13Ok,q80xRead14Ok⟩⟩⟩,⟨q80xRead15Ok,q80xRead16Ok⟩,⟨q80xRead17Ok,q80xRead18Ok⟩⟩,⟨⟨q80xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q80xRead20Ok,⟨q80xRead21Ok,q80xRead22Ok⟩⟩,⟨q80xRead10Ok,q80xRead14Ok⟩,⟨⟨q80xRead9Ok,⟨q80xRead10Ok,q80xRead11Ok⟩⟩,⟨q80xRead12Ok,⟨q80xRead13Ok,q80xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q80xRead23Ok,q80xRead24Ok⟩,⟨q80xRead25Ok,q80xRead26Ok⟩,q80xRead27Ok,q80xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q80xRead29Ok,q80xRead30Ok⟩,⟨q80xRead10Ok,q80xRead14Ok⟩,⟨⟨q80xRead9Ok,⟨q80xRead10Ok,q80xRead11Ok⟩⟩,⟨q80xRead12Ok,⟨q80xRead13Ok,q80xRead14Ok⟩⟩⟩,⟨q80xRead31Ok,q80xRead32Ok⟩⟩)⟩
def q80xPay : RefinedRead := ⟨⟨q80xRead33,q80xRead34⟩,⟨q80xRead35,⟨q80xRead36,q80xRead37⟩,⟨q80xRead36,q80xRead37⟩⟩,⟨q80xRead38,⟨q80xRead33,q80xRead34⟩,⟨q80xRead33,q80xRead34⟩⟩,(.right ⟨⟨packedWord(8,35,288231434849601623,0x24dff1b7f49bfe36fea57b0ff77bc1267e078f2ab61af1e556c35),packedWord(8,36,288231489809965951,0xa1ab6d361a1ab6d36136594865c36594865c3dd1ed030000000000026f8542f026f8542f),packedWord(8,33,288231477141447868,0xa5735da652b9aed30f2bd3f5e795e9faf7ec35e1680000000055253fd22a929fe9),packedWord(8,33,288231477141447869,0xa5735da652b9aed30f2bd3f5e795e9faf7ec35e1680000000055253fd22a929fe9)⟩,⟨packedWord(8,36,288231313111175563,0x90be38c23a796dc4e132ef1d3d48c479608dbfae4a916000000000a0a8e6f51b82280432),packedWord(8,36,288231326055907141,0x838cd255e9a2b358d836a5cedb2912f7abcbc3ddf5c6e0000000008b3d872f6a2dd13f62),packedWord(8,36,288231319539138017,0x8a3a5e23aa0f64a65734c46a2928eb47c088c1c1116a5000000000961103a73ad9d87cd4),packedWord(8,36,288231319539138018,0x8a3a5e23aa0f64a65734c46a2928eb47c088c1c1116a5000000000961103a73ad9d87cd4)⟩⟩),⟨⟨packedWord(8,45,288273421433636253,0x670e32c60c13fa6f0255264706c99ece94ce1c658c1829a95682fbd2000000000001fd37812a933352ad05f7a4),packedWord(8,45,288289083627630859,0x7c7341e7d82cf564ddaa5c8a9406a03f02b9f8f7fd6c5a6b7bae12de0000000000027ab26ed52e58aec513d2ef),packedWord(8,45,288280274892380170,0x70d6e9a24cd46b816a27b6088c63968d8ec9861215630a2117d2015b80000000000235c0b513db15b744806fce),packedWord(8,45,288280274892380171,0x70d6e9a24cd46b816a27b6088c63968d8ec9861215630a2117d2015b80000000000235c0b513db15b744806fce)⟩,⟨packedWord(8,36,288231528430003438,0xce0139b96ce0139b9665cb9ea5865cb9ea58ce0139b96000000000329976d50329976d50),packedWord(8,37,288231542012696617,0xb9a5f35ee5cd2f9af7136cf864449b67c3222830b0142f000000000066644fc8e333227e47),packedWord(8,37,288231535201453483,0x8fbadba4f47dd6dd27900bd04db8805e826dc74e74a97b000000000065cb2c34a32e5961a5),packedWord(8,37,288231535201453484,0x8fbadba4f47dd6dd27900bd04db8805e826dc74e74a97b000000000065cb2c34a32e5961a5)⟩⟩⟩
theorem q80xPayValid : q80xPay.Valid 8 := ⟨⟨q80xRead33Ok,q80xRead34Ok⟩,⟨q80xRead35Ok,⟨q80xRead36Ok,q80xRead37Ok⟩,⟨q80xRead36Ok,q80xRead37Ok⟩⟩,⟨q80xRead38Ok,⟨q80xRead33Ok,q80xRead34Ok⟩,⟨q80xRead33Ok,q80xRead34Ok⟩⟩,True.intro⟩
theorem q80xCheck : Mixed.LeafData.refined q80xLeaf 8 pMidSix .small q80xInput q80xPay = true := by decide +kernel
theorem q80xDone  : Solved pMidSix .small 1 8 q80xInput := Mixed.refined q80xLeafValid q80xPayValid q80xCheck
end FreeOrder.FullInfo.Packed.GenSixSmall
