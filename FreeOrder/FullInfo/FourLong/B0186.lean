import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page05
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.AuxGrid.Page07
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q186xRead1 : Source := ((Grid.page6656.discount.append 512 Grid.page18432.discount).append 1024 (Grid.page3072.discount.append 512 Grid.page3584.discount))
private theorem q186xRead1Ok : q186xRead1.Valid 2048 Sample.v := ((Grid.verified6656.1.append Grid.verified18432.1).append (Grid.verified3072.1.append Grid.verified3584.1))
private def q186xRead2 : Source := (q186xRead1.block 6 0x10007000580020001000100)
private theorem q186xRead2Ok : q186xRead2.Valid 6 Sample.v := (q186xRead1Ok.block (m:=6) (code:=0x10007000580020001000100) (by decide +kernel))
private def q186xRead3 : Source := (((Grid.page7680.discount.append 512 Grid.page7168.discount).append 1024 (Grid.page18432.discount.append 512 Grid.page3584.discount)).append 2048 Grid.page4608.discount)
private theorem q186xRead3Ok : q186xRead3.Valid 2560 Sample.v := (((Grid.verified7680.1.append Grid.verified7168.1).append (Grid.verified18432.1.append Grid.verified3584.1)).append Grid.verified4608.1)
private def q186xRead4 : Source := (q186xRead3.block 6 0x8000700058002800000)
private theorem q186xRead4Ok : q186xRead4.Valid 6 Sample.v := (q186xRead3Ok.block (m:=6) (code:=0x8000700058002800000) (by decide +kernel))
private def q186xRead5 : Source := (Grid.page0.discount.pull 6 0xf80000)
private theorem q186xRead5Ok : q186xRead5.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0xf80000)
private def q186xRead6 : Source := (Grid.page0.discount.pull 6 0x201008fc0201)
private theorem q186xRead6Ok : q186xRead6.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x201008fc0201)
private def q186xRead7 : Source := ((Grid.page5120.discount.append 512 Grid.page6656.discount).append 1024 (Grid.page2560.discount.append 512 Grid.page3072.discount))
private theorem q186xRead7Ok : q186xRead7.Valid 2048 Sample.v := ((Grid.verified5120.1.append Grid.verified6656.1).append (Grid.verified2560.1.append Grid.verified3072.1))
private def q186xRead8 : Source := (q186xRead7.block 6 0x13f071005dc034200970097)
private theorem q186xRead8Ok : q186xRead8.Valid 6 Sample.v := (q186xRead7Ok.block (m:=6) (code:=0x13f071005dc034200970097) (by decide +kernel))
private def q186xRead9 : Source := (q186xRead7.block 6 0x140071105dd034300980098)
private theorem q186xRead9Ok : q186xRead9.Valid 6 Sample.v := (q186xRead7Ok.block (m:=6) (code:=0x140071105dd034300980098) (by decide +kernel))
private def q186xRead10 : Source := (((Grid.page4608.discount.pull 2 0x22e74).append 2 (Grid.page10752.discount.slice 417 1)).append 3 ((Grid.page2560.discount.pull 2 0x2c05c).append 2 (Grid.page4608.discount.slice 63 1)))
private theorem q186xRead10Ok : q186xRead10.Valid 6 Sample.v :=
  (((Grid.verified4608.1.pullFull 2 0x22e74).append (Grid.verified10752.1.slice (i:=417) (m:=1) (by decide +kernel))).append ((Grid.verified2560.1.pullFull 2 0x2c05c).append (Grid.verified4608.1.slice (i:=63) (m:=1) (by decide +kernel))))
private def q186xRead11 : Source := (((Grid.page6144.discount.append 512 Grid.page5632.discount).append 1024 (Grid.page12800.discount.append 512 Grid.page3072.discount)).append 2048 Grid.page3584.discount)
private theorem q186xRead11Ok : q186xRead11.Valid 2560 Sample.v := (((Grid.verified6144.1.append Grid.verified5632.1).append (Grid.verified12800.1.append Grid.verified3072.1)).append Grid.verified3584.1)
private def q186xRead12 : Source := (q186xRead11.block 6 0x33109c3071d048502650099)
private theorem q186xRead12Ok : q186xRead12.Valid 6 Sample.v := (q186xRead11Ok.block (m:=6) (code:=0x33109c3071d048502650099) (by decide +kernel))
private def q186xRead13 : Source := (((Grid.aux1280.phi.append 256 Grid.aux1536.phi).append 512 (Grid.aux5632.phi.append 256 Grid.aux256.phi)).append 1024 Grid.aux512.phi)
private theorem q186xRead13Ok : q186xRead13.Valid 1280 Sample.phi := (((Grid.certified1280.phi.append Grid.certified1536.phi).append (Grid.certified5632.phi.append Grid.certified256.phi)).append Grid.certified512.phi)
private def q186xRead14 : Source := (q186xRead13.block 6 0x1ce043c03e202fa011a0066)
private theorem q186xRead14Ok : q186xRead14.Valid 6 Sample.phi := (q186xRead13Ok.block (m:=6) (code:=0x1ce043c03e202fa011a0066) (by decide +kernel))
private def q186xRead15 : Source := (((Grid.aux1280.dphi.append 256 Grid.aux1536.dphi).append 512 (Grid.aux5632.dphi.append 256 Grid.aux256.dphi)).append 1024 Grid.aux512.dphi)
private theorem q186xRead15Ok : q186xRead15.Valid 1280 Sample.dphi := (((Grid.certified1280.dphi.append Grid.certified1536.dphi).append (Grid.certified5632.dphi.append Grid.certified256.dphi)).append Grid.certified512.dphi)
private def q186xRead16 : Source := (q186xRead15.block 6 0x1ce043c03e202fa011a0066)
private theorem q186xRead16Ok : q186xRead16.Valid 6 Sample.dphi := (q186xRead15Ok.block (m:=6) (code:=0x1ce043c03e202fa011a0066) (by decide +kernel))
private def q186xRead17 : Source := (q186xRead15.block 6 0x1cf043d03e302fb011b0067)
private theorem q186xRead17Ok : q186xRead17.Valid 6 Sample.dphi := (q186xRead15Ok.block (m:=6) (code:=0x1cf043d03e302fb011b0067) (by decide +kernel))
private def q186xRead18 : Source := ((Grid.aux2048.phi.append 256 Grid.aux1792.phi).append 512 (Grid.aux7168.phi.append 256 Grid.aux768.phi))
private theorem q186xRead18Ok : q186xRead18.Valid 1024 Sample.phi := ((Grid.certified2048.phi.append Grid.certified1792.phi).append (Grid.certified7168.phi.append Grid.certified768.phi))
private def q186xRead19 : Source := (q186xRead18.block 6 0xc1039f0324025e01e9008b)
private theorem q186xRead19Ok : q186xRead19.Valid 6 Sample.phi := (q186xRead18Ok.block (m:=6) (code:=0xc1039f0324025e01e9008b) (by decide +kernel))
private def q186xRead20 : Source := ((Grid.aux2048.dphi.append 256 Grid.aux1792.dphi).append 512 (Grid.aux7168.dphi.append 256 Grid.aux768.dphi))
private theorem q186xRead20Ok : q186xRead20.Valid 1024 Sample.dphi := ((Grid.certified2048.dphi.append Grid.certified1792.dphi).append (Grid.certified7168.dphi.append Grid.certified768.dphi))
private def q186xRead21 : Source := (q186xRead20.block 6 0xc1039f0324025e01e9008b)
private theorem q186xRead21Ok : q186xRead21.Valid 6 Sample.dphi := (q186xRead20Ok.block (m:=6) (code:=0xc1039f0324025e01e9008b) (by decide +kernel))
private def q186xRead22 : Source := (q186xRead20.block 6 0xc203a00325025f01ea008c)
private theorem q186xRead22Ok : q186xRead22.Valid 6 Sample.dphi := (q186xRead20Ok.block (m:=6) (code:=0xc203a00325025f01ea008c) (by decide +kernel))
private def q186xRead23 : Source := (((Grid.aux1280.sinc.append 256 Grid.aux1536.sinc).append 512 (Grid.aux5632.sinc.append 256 Grid.aux256.sinc)).append 1024 Grid.aux512.sinc)
private theorem q186xRead23Ok : q186xRead23.Valid 1280 Sample.sinc := (((Grid.certified1280.sinc.append Grid.certified1536.sinc).append (Grid.certified5632.sinc.append Grid.certified256.sinc)).append Grid.certified512.sinc)
private def q186xRead24 : Source := (q186xRead23.block 6 0x1ce043c03e202fa011a0066)
private theorem q186xRead24Ok : q186xRead24.Valid 6 Sample.sinc := (q186xRead23Ok.block (m:=6) (code:=0x1ce043c03e202fa011a0066) (by decide +kernel))
private def q186xRead25 : Source := ((Grid.aux2048.sinc.append 256 Grid.aux1792.sinc).append 512 (Grid.aux7168.sinc.append 256 Grid.aux768.sinc))
private theorem q186xRead25Ok : q186xRead25.Valid 1024 Sample.sinc := ((Grid.certified2048.sinc.append Grid.certified1792.sinc).append (Grid.certified7168.sinc.append Grid.certified768.sinc))
private def q186xRead26 : Source := (q186xRead25.block 6 0xc203a00325025f01ea008c)
private theorem q186xRead26Ok : q186xRead26.Valid 6 Sample.sinc := (q186xRead25Ok.block (m:=6) (code:=0xc203a00325025f01ea008c) (by decide +kernel))
private def q186xRead27 : Source := (((Grid.aux1280.th.append 256 Grid.aux1536.th).append 512 (Grid.aux5632.th.append 256 Grid.aux256.th)).append 1024 Grid.aux512.th)
private theorem q186xRead27Ok : q186xRead27.Valid 1280 Sample.th := (((Grid.certified1280.th.append Grid.certified1536.th).append (Grid.certified5632.th.append Grid.certified256.th)).append Grid.certified512.th)
private def q186xRead28 : Source := (q186xRead27.block 6 0x1ce043c03e202fa011a0066)
private theorem q186xRead28Ok : q186xRead28.Valid 6 Sample.th := (q186xRead27Ok.block (m:=6) (code:=0x1ce043c03e202fa011a0066) (by decide +kernel))
private def q186xRead29 : Source := ((Grid.aux2048.th.append 256 Grid.aux1792.th).append 512 (Grid.aux7168.th.append 256 Grid.aux768.th))
private theorem q186xRead29Ok : q186xRead29.Valid 1024 Sample.th := ((Grid.certified2048.th.append Grid.certified1792.th).append (Grid.certified7168.th.append Grid.certified768.th))
private def q186xRead30 : Source := (q186xRead29.block 6 0xc203a00325025f01ea008c)
private theorem q186xRead30Ok : q186xRead30.Valid 6 Sample.th := (q186xRead29Ok.block (m:=6) (code:=0xc203a00325025f01ea008c) (by decide +kernel))
private def q186xRead31 : Source := (((Grid.page7168.discount.append 512 Grid.page6656.discount).append 1024 (Grid.page18432.discount.append 512 Grid.page3584.discount)).append 2048 Grid.page4096.discount)
private theorem q186xRead31Ok : q186xRead31.Valid 2560 Sample.v := (((Grid.verified7168.1.append Grid.verified6656.1).append (Grid.verified18432.1.append Grid.verified3584.1)).append Grid.verified4096.1)
private def q186xRead32 : Source := (q186xRead31.block 6 0x800880064004c003c00080)
private theorem q186xRead32Ok : q186xRead32.Valid 6 Sample.v := (q186xRead31Ok.block (m:=6) (code:=0x800880064004c003c00080) (by decide +kernel))
private def q186xRead33 : Source := ((Grid.aux1536.phi.append 256 Grid.aux1792.phi).append 512 (Grid.aux6400.phi.append 256 Grid.aux512.phi))
private theorem q186xRead33Ok : q186xRead33.Valid 1024 Sample.phi := ((Grid.certified1536.phi.append Grid.certified1792.phi).append (Grid.certified6400.phi.append Grid.certified512.phi))
private def q186xRead34 : Source := (q186xRead33.block 6 0x1e003e503af029a01bf00e7)
private theorem q186xRead34Ok : q186xRead34.Valid 6 Sample.phi := (q186xRead33Ok.block (m:=6) (code:=0x1e003e503af029a01bf00e7) (by decide +kernel))
private def q186xRead35 : Source := ((Grid.aux1536.dphi.append 256 Grid.aux1792.dphi).append 512 (Grid.aux6400.dphi.append 256 Grid.aux512.dphi))
private theorem q186xRead35Ok : q186xRead35.Valid 1024 Sample.dphi := ((Grid.certified1536.dphi.append Grid.certified1792.dphi).append (Grid.certified6400.dphi.append Grid.certified512.dphi))
private def q186xRead36 : Source := (q186xRead35.block 6 0x1e003e503af029a01bf00e7)
private theorem q186xRead36Ok : q186xRead36.Valid 6 Sample.dphi := (q186xRead35Ok.block (m:=6) (code:=0x1e003e503af029a01bf00e7) (by decide +kernel))
private def q186xRead37 : Source := (q186xRead35.block 6 0x1e103e603b0029b01c000e8)
private theorem q186xRead37Ok : q186xRead37.Valid 6 Sample.dphi := (q186xRead35Ok.block (m:=6) (code:=0x1e103e603b0029b01c000e8) (by decide +kernel))
private def q186xRead38 : Source := ((Grid.page6656.price.append 512 Grid.page18432.price).append 1024 (Grid.page3072.price.append 512 Grid.page3584.price))
private theorem q186xRead38Ok : q186xRead38.Valid 2048 Sample.U := ((Grid.verified6656.2.append Grid.verified18432.2).append (Grid.verified3072.2.append Grid.verified3584.2))
private def q186xRead39 : Source := (q186xRead38.block 6 0x10007000580020001000100)
private theorem q186xRead39Ok : q186xRead39.Valid 6 Sample.U := (q186xRead38Ok.block (m:=6) (code:=0x10007000580020001000100) (by decide +kernel))
private def q186xRead40 : Source := (((Grid.page7680.price.append 512 Grid.page7168.price).append 1024 (Grid.page18432.price.append 512 Grid.page3584.price)).append 2048 Grid.page4608.price)
private theorem q186xRead40Ok : q186xRead40.Valid 2560 Sample.U := (((Grid.verified7680.2.append Grid.verified7168.2).append (Grid.verified18432.2.append Grid.verified3584.2)).append Grid.verified4608.2)
private def q186xRead41 : Source := (q186xRead40.block 6 0x108010701058102810001)
private theorem q186xRead41Ok : q186xRead41.Valid 6 Sample.U := (q186xRead40Ok.block (m:=6) (code:=0x108010701058102810001) (by decide +kernel))
private def q186xRead42 : Source := (((Grid.page7168.price.append 512 Grid.page6656.price).append 1024 (Grid.page18432.price.append 512 Grid.page3584.price)).append 2048 Grid.page4096.price)
private theorem q186xRead42Ok : q186xRead42.Valid 2560 Sample.U := (((Grid.verified7168.2.append Grid.verified6656.2).append (Grid.verified18432.2.append Grid.verified3584.2)).append Grid.verified4096.2)
private def q186xRead43 : Source := (q186xRead42.block 6 0x800880064004c003c00080)
private theorem q186xRead43Ok : q186xRead43.Valid 6 Sample.U := (q186xRead42Ok.block (m:=6) (code:=0x800880064004c003c00080) (by decide +kernel))
private def q186xRead44 : Source := (q186xRead42.block 6 0x810881064104c103c10081)
private theorem q186xRead44Ok : q186xRead44.Valid 6 Sample.U := (q186xRead42Ok.block (m:=6) (code:=0x810881064104c103c10081) (by decide +kernel))
private def q186xRead45 : Source := (Grid.page0.discount.pull 6 0xd013074f4c4a3)
private theorem q186xRead45Ok : q186xRead45.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0xd013074f4c4a3)
private def q186xRead46 : Source := (Grid.page0.discount.pull 6 0x6e0a041f86a52)
private theorem q186xRead46Ok : q186xRead46.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x6e0a041f86a52)
private def q186xRead47 : Source := ((Grid.aux1536.psi.append 256 Grid.aux1792.psi).append 512 (Grid.aux6400.psi.append 256 Grid.aux512.psi))
private theorem q186xRead47Ok : q186xRead47.Valid 1024 Sample.psi := ((Grid.certified1536.psi.append Grid.certified1792.psi).append (Grid.certified6400.psi.append Grid.certified512.psi))
private def q186xRead48 : Source := (q186xRead47.block 6 0x1e003e503af029a01bf00e7)
private theorem q186xRead48Ok : q186xRead48.Valid 6 Sample.psi := (q186xRead47Ok.block (m:=6) (code:=0x1e003e503af029a01bf00e7) (by decide +kernel))
private def q186xRead49 : Source := (q186xRead47.block 6 0x1e103e603b0029b01c000e8)
private theorem q186xRead49Ok : q186xRead49.Valid 6 Sample.psi := (q186xRead47Ok.block (m:=6) (code:=0x1e103e603b0029b01c000e8) (by decide +kernel))
private def q186xRead50 : Source := (((Grid.aux1280.psi.append 256 Grid.aux1536.psi).append 512 (Grid.aux5632.psi.append 256 Grid.aux256.psi)).append 1024 Grid.aux512.psi)
private theorem q186xRead50Ok : q186xRead50.Valid 1280 Sample.psi := (((Grid.certified1280.psi.append Grid.certified1536.psi).append (Grid.certified5632.psi.append Grid.certified256.psi)).append Grid.certified512.psi)
private def q186xRead51 : Source := (q186xRead50.block 6 0x1ce043c03e202fa011a0066)
private theorem q186xRead51Ok : q186xRead51.Valid 6 Sample.psi := (q186xRead50Ok.block (m:=6) (code:=0x1ce043c03e202fa011a0066) (by decide +kernel))
private def q186xRead52 : Source := ((Grid.aux2048.psi.append 256 Grid.aux1792.psi).append 512 (Grid.aux7168.psi.append 256 Grid.aux768.psi))
private theorem q186xRead52Ok : q186xRead52.Valid 1024 Sample.psi := ((Grid.certified2048.psi.append Grid.certified1792.psi).append (Grid.certified7168.psi.append Grid.certified768.psi))
private def q186xRead53 : Source := (q186xRead52.block 6 0xc203a00325025f01ea008c)
private theorem q186xRead53Ok : q186xRead53.Valid 6 Sample.psi := (q186xRead52Ok.block (m:=6) (code:=0xc203a00325025f01ea008c) (by decide +kernel))
def q186xInput : Cubes := ⟨⟨⟨packedWord(6,42,288231303864647680,0x36000000000180000000000000000003a80000000036000000000d800000000),true⟩,⟨packedWord(6,42,288231406943862784,0x3c000000000300000000000000000003a80000000036000000000f000000000),true⟩⟩,⟨⟨packedWord(6,0,288230409137060577,0x0),true⟩,⟨packedWord(6,34,288230412435595460,0x3126e97924dd2f1ab9374bc6ac000000009374bc6ae4dd2f1ab),true⟩⟩,⟨⟨packedWord(6,46,288234696620376064,0x2903200000000bb7c000000000000000002bf110000000232740000000752d8000000),true⟩,⟨packedWord(6,46,288236307098894336,0x29032000000000000000000000000000003055f8000000232740000000752d8000000),true⟩⟩,⟨⟨packedWord(6,40,288230376151711744,0x80000000008000000000c000000000),true⟩,⟨packedWord(6,0,288231475663339520,0x0),true⟩⟩⟩
def q186xLeaf : LeafData := ⟨⟨⟨q186xRead2,q186xRead4⟩,⟨⟨packedWord(6,34,288230376151711744,0x3e000000000000000000000000),true⟩,⟨q186xRead5,q186xRead6⟩⟩,⟨⟨packedWord(6,40,288231191121756160,0x963000000013400000000000000000f6600000008bb00000008bb0000000),true⟩,⟨q186xRead8,q186xRead9⟩⟩,⟨packedWord(6,43,288256554999991893,0x1fbefbefc4b00000000000000000000019f959c4343c000000000000000000000),packedWord(6,0,288267026539304589,0x0)⟩,⟨q186xRead10,q186xRead12⟩,⟨⟨q186xRead14,⟨q186xRead16,q186xRead17⟩⟩,⟨q186xRead19,⟨q186xRead21,q186xRead22⟩⟩⟩,⟨q186xRead24,q186xRead26⟩,⟨q186xRead28,q186xRead30⟩,⟨⟨packedWord(6,38,288231477655455006,0x39d443e7da90236ccf9f4d1b87f64000000000407c6970f4bef8b5312),packedWord(6,39,288231480389387252,0xe05843bd9504ccf3923bef47b77700000000000c6a4b5a3e9b36d144d1)⟩,⟨packedWord(6,43,288246114773169479,0x35e010372911a7180cda962a16d02906a00000000001fa36ee2e70bc8b2600ba5),packedWord(6,44,288248068821515296,0xae7f79d1c1b82df6c1e22d70c0f5fcefd00000000000aa585f7a354b58492a17fb)⟩,⟨packedWord(6,38,288230396615363846,0x2e627adb5aab1b21448aac6c851200000000003524b73784f5d5fe374),packedWord(6,38,288230399119886099,0x32cf974f57191110d94ef34b7aed00000000003b205fa5a1166d520b5)⟩,⟨packedWord(6,40,288230376151711744,0xfcac0b4d4a00000000000000000000),true⟩,⟨packedWord(6,42,288232180392311477,0x48a96f2f174000000000000065280b07289c2edf2a4062f594c6cde6f06046a),true⟩⟩⟩,⟨⟨q186xRead32,(some ⟨⟨q186xRead34,⟨q186xRead36,q186xRead37⟩⟩,⟨q186xRead16,q186xRead22⟩,⟨⟨q186xRead14,⟨q186xRead16,q186xRead17⟩⟩,⟨q186xRead19,⟨q186xRead21,q186xRead22⟩⟩⟩⟩)⟩,⟨⟨q186xRead39,q186xRead41⟩,⟨q186xRead43,q186xRead44⟩,q186xRead45,q186xRead46,⟨packedWord(6,40,288231486898382370,0x2bc10a97117872bf2d08a229f0f6d10000000000313c0ff0f42bc10a9711),packedWord(6,40,288231488015026012,0x373a37a4c7a1e762af20be5250a7a30000000000373a37a4c7373a37a4c7)⟩,⟨packedWord(6,41,288231345331780183,0x9f365d05b607065d0e380000000000668eb9902309f365d05b64f9b2e82db),packedWord(6,41,288231345331951044,0x9f366159a607065d386c0000000000668ebe164209f366159a64f9b30acd3)⟩,⟨packedWord(6,41,288231375503326620,0xbd0cdbc69e0f8853015e0000000000669b2fa6f54a6cbaae0525e866de34f),packedWord(6,41,288231375503508284,0xbd0ce131fa0f885363460000000000669b3440c98a6cbaf90085e867098fd)⟩⟩,⟨⟨packedWord(6,38,288230396615363846,0x2e627adb5aab1b21448aac6c851200000000003524b73784f5d5fe374),packedWord(6,38,288230399119886099,0x32cf974f57191110d94ef34b7aed00000000003b205fa5a1166d520b5),packedWord(6,38,288230397795412585,0x307fc5c6e2de02ee682c7800ba8f400000000037f9ce2479051ea4aaf),packedWord(6,38,288230397795412586,0x307fc5c6e2de02ee682c7800ba8f400000000037f9ce2479051ea4aaf)⟩,⟨packedWord(6,39,288230772645112008,0x2493962ada74661b098ef35bcbb232000000000277efe8796ca8d5dfcbe),packedWord(6,39,288230827486557751,0x254099dc83f7816c556af7d6db7b00000000000281bbfcc98d64ddf1e78),packedWord(6,39,288230799005520510,0x248da40f10764f8e1649f183e596900000000002503ca25c5d06219f5c0),packedWord(6,39,288230799005520511,0x248da40f10764f8e1649f183e596900000000002503ca25c5d06219f5c0)⟩,⟨packedWord(6,40,288230683229154699,0x31d61dbfc004ede1c6f10000000000a8817d189131d61dbfc031d61dbfc0),packedWord(6,40,288230704400025141,0x38e5e6e7d10a6a2eedb30000000000a4ed1f360732e6b0c42938e5e6e7d1),packedWord(6,40,288230693709821810,0x3563e03f75079b9d6cce0000000000a6c11d3340326421de9f3563e03f75),packedWord(6,40,288230693709821811,0x3563e03f75079b9d6cce0000000000a6c11d3340326421de9f3563e03f75)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,39,288230658479969279,0x108471542316bf5964ef7a4f2c1fdc2752869b28aa0053857),packedWord(6,39,288230722459380974,0x153868450628689c0e3d6f67d0dc2406c2db4070d4a160877),packedWord(6,39,288230689218112401,0x12c5fc55751df80408cd7604828e2417d8cefad0be9fdba33),packedWord(6,39,288230689218112402,0x12c5fc55751df80408cd7604828e2417d8cefad0be9fdba33)⟩⟩,⟨packedWord(6,41,288231345331780183,0x9f365d05b607065d0e380000000000668eb9902309f365d05b64f9b2e82db),packedWord(6,41,288231375503508284,0xbd0ce131fa0f885363460000000000669b3440c98a6cbaf90085e867098fd),packedWord(6,41,288231360142840413,0xadf2cc65120b1a33ba080000000000669bfa911f4a30d0c4d0e56f9663289),packedWord(6,41,288231360142840414,0xadf2cc65120b1a33ba080000000000669bfa911f4a30d0c4d0e56f9663289)⟩,⟨packedWord(6,41,288230756021412124,0x20bea496990af3212725d51c9e5b6701244c873cc145f69f509),packedWord(6,41,288230881684515688,0x3371d2371d1854929915e6bf9628a08039e8f5cfa1ea41ebfbc),packedWord(6,41,288230813842902330,0x28e30678a10ff31b4cfc5d5f2815aac0bd883bbf018e877362c),packedWord(6,41,288230813842902331,0x28e30678a10ff31b4cfc5d5f2815aac0bd883bbf018e877362c)⟩,⟨⟨packedWord(6,43,288256554999991893,0x1fbefbefc4b00000000000000000000019f959c4343c000000000000000000000),packedWord(6,0,288267026539304589,0x0),packedWord(6,42,288260918141372139,0xa19dbcc51e4000000000000000000003f7df7dfbc8000000000000000000000),packedWord(6,42,288260918141372140,0xa19dbcc51e4000000000000000000003f7df7dfbc8000000000000000000000)⟩,⟨packedWord(6,41,288230756021412124,0x20bea496990af3212725d51c9e5b6701244c873cc145f69f509),packedWord(6,41,288230881684515688,0x3371d2371d1854929915e6bf9628a08039e8f5cfa1ea41ebfbc),packedWord(6,41,288230813842902330,0x28e30678a10ff31b4cfc5d5f2815aac0bd883bbf018e877362c),packedWord(6,41,288230813842902331,0x28e30678a10ff31b4cfc5d5f2815aac0bd883bbf018e877362c)⟩,packedWord(6,41,288230756021412124,0x20bea496990af3212725d51c9e5b6701244c873cc145f69f509),packedWord(6,41,288230881684515688,0x3371d2371d1854929915e6bf9628a08039e8f5cfa1ea41ebfbc)⟩⟩,(some ⟨⟨⟨q186xRead48,q186xRead49⟩,⟨q186xRead16,q186xRead22⟩,⟨⟨q186xRead14,⟨q186xRead16,q186xRead17⟩⟩,⟨q186xRead19,⟨q186xRead21,q186xRead22⟩⟩⟩,⟨q186xRead51,q186xRead53⟩,⟨packedWord(6,40,288230774909112167,0x637ae66e1f87408788b38ada7e44d400000000006911a39bdf64d81f0c46),packedWord(6,39,288230868924851956,0x2d5414b5d77bc87a380ffcf30479820000000002fc3b64727647b78b58e)⟩⟩,⟨packedWord(6,41,288231308077853969,0x6c8dc00444052c1590ec00000000004e6b824921c7691b7e60c3780817736),packedWord(6,41,288231360715641713,0x98645a017c0f56da3b14000000000056f319904bc83c5f5c75052a49828d8),packedWord(6,41,288231333673880360,0x80c8c5052e09e2aaefc70000000000527bf2cbb087ce2af894843e9a96765),packedWord(6,41,288231333673880361,0x80c8c5052e09e2aaefc70000000000527bf2cbb087ce2af894843e9a96765)⟩⟩)⟩
theorem q186xLeafValid : q186xLeaf.Valid 6 := ⟨⟨⟨q186xRead2Ok,q186xRead4Ok⟩,⟨q186xRead5Ok,q186xRead6Ok⟩,⟨q186xRead8Ok,q186xRead9Ok⟩,⟨q186xRead10Ok,q186xRead12Ok⟩,⟨⟨q186xRead14Ok,⟨q186xRead16Ok,q186xRead17Ok⟩⟩,⟨q186xRead19Ok,⟨q186xRead21Ok,q186xRead22Ok⟩⟩⟩,⟨q186xRead24Ok,q186xRead26Ok⟩,⟨q186xRead28Ok,q186xRead30Ok⟩⟩,⟨⟨q186xRead32Ok,(by intro t ht; cases ht; exact ⟨⟨q186xRead34Ok,⟨q186xRead36Ok,q186xRead37Ok⟩⟩,⟨q186xRead16Ok,q186xRead22Ok⟩,⟨⟨q186xRead14Ok,⟨q186xRead16Ok,q186xRead17Ok⟩⟩,⟨q186xRead19Ok,⟨q186xRead21Ok,q186xRead22Ok⟩⟩⟩⟩)⟩,⟨⟨q186xRead39Ok,q186xRead41Ok⟩,⟨q186xRead43Ok,q186xRead44Ok⟩,q186xRead45Ok,q186xRead46Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q186xRead48Ok,q186xRead49Ok⟩,⟨q186xRead16Ok,q186xRead22Ok⟩,⟨⟨q186xRead14Ok,⟨q186xRead16Ok,q186xRead17Ok⟩⟩,⟨q186xRead19Ok,⟨q186xRead21Ok,q186xRead22Ok⟩⟩⟩,⟨q186xRead51Ok,q186xRead53Ok⟩⟩)⟩
theorem q186xCheck : Mixed.LeafData.direct q186xLeaf 6 pMiddleFour .long q186xInput = true := by decide +kernel
theorem q186xDone  : Solved pMiddleFour .long 1 6 q186xInput := Mixed.direct q186xLeafValid q186xCheck
end FreeOrder.FullInfo.Packed.GenFourLong
