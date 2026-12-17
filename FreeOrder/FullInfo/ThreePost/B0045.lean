import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.MiddleThree
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenThreePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q45xRead1 : Source := (((Grid.page18432.discount.slice 0 1).append 1 (Grid.page17408.discount.slice 256 1)).append 2 (Grid.page18944.discount.slice 256 1))
private theorem q45xRead1Ok : q45xRead1.Valid 3 Sample.v :=
  (((Grid.verified18432.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified17408.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified18944.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q45xRead2 : Source := ((Grid.page18432.discount.pull 2 0x180).append 2 (Grid.page19968.discount.slice 0 1))
private theorem q45xRead2Ok : q45xRead2.Valid 3 Sample.v :=
  ((Grid.verified18432.1.pullFull 2 0x180).append (Grid.verified19968.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q45xRead3 : Source := (Grid.page0.discount.pull 3 0xa45029)
private theorem q45xRead3Ok : q45xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0xa45029)
private def q45xRead4 : Source := (Grid.page0.discount.pull 3 0xa8522a)
private theorem q45xRead4Ok : q45xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0xa8522a)
private def q45xRead5 : Source := (Grid.page7168.discount.pull 3 0x1c0205)
private theorem q45xRead5Ok : q45xRead5.Valid 3 Sample.v :=
  (Grid.verified7168.1.pullFull 3 0x1c0205)
private def q45xRead6 : Source := (Grid.page7168.discount.pull 3 0x200406)
private theorem q45xRead6Ok : q45xRead6.Valid 3 Sample.v :=
  (Grid.verified7168.1.pullFull 3 0x200406)
private def q45xRead7 : Source := ((Grid.page16896.discount.pull 2 0x23b4d).append 2 (Grid.page17920.discount.slice 77 1))
private theorem q45xRead7Ok : q45xRead7.Valid 3 Sample.v :=
  ((Grid.verified16896.1.pullFull 2 0x23b4d).append (Grid.verified17920.1.slice (i:=77) (m:=1) (by decide +kernel)))
private def q45xRead8 : Source := ((Grid.page17920.discount.pull 2 0x35d4e).append 2 (Grid.page18944.discount.slice 462 1))
private theorem q45xRead8Ok : q45xRead8.Valid 3 Sample.v :=
  ((Grid.verified17920.1.pullFull 2 0x35d4e).append (Grid.verified18944.1.slice (i:=462) (m:=1) (by decide +kernel)))
private def q45xRead9 : Source := (((Grid.aux512.phi.slice 49 1).append 1 (Grid.aux0.phi.slice 81 1)).append 2 (Grid.aux512.phi.slice 49 1))
private theorem q45xRead9Ok : q45xRead9.Valid 3 Sample.phi :=
  (((Grid.certified512.phi.slice (i:=49) (m:=1) (by decide +kernel)).append (Grid.certified0.phi.slice (i:=81) (m:=1) (by decide +kernel))).append (Grid.certified512.phi.slice (i:=49) (m:=1) (by decide +kernel)))
private def q45xRead10 : Source := (((Grid.aux512.dphi.slice 49 1).append 1 (Grid.aux0.dphi.slice 81 1)).append 2 (Grid.aux512.dphi.slice 49 1))
private theorem q45xRead10Ok : q45xRead10.Valid 3 Sample.dphi :=
  (((Grid.certified512.dphi.slice (i:=49) (m:=1) (by decide +kernel)).append (Grid.certified0.dphi.slice (i:=81) (m:=1) (by decide +kernel))).append (Grid.certified512.dphi.slice (i:=49) (m:=1) (by decide +kernel)))
private def q45xRead11 : Source := (((Grid.aux512.dphi.slice 50 1).append 1 (Grid.aux0.dphi.slice 82 1)).append 2 (Grid.aux512.dphi.slice 50 1))
private theorem q45xRead11Ok : q45xRead11.Valid 3 Sample.dphi :=
  (((Grid.certified512.dphi.slice (i:=50) (m:=1) (by decide +kernel)).append (Grid.certified0.dphi.slice (i:=82) (m:=1) (by decide +kernel))).append (Grid.certified512.dphi.slice (i:=50) (m:=1) (by decide +kernel)))
private def q45xRead12 : Source := (((Grid.aux1024.phi.slice 178 1).append 1 (Grid.aux256.phi.slice 226 1)).append 2 (Grid.aux1024.phi.slice 178 1))
private theorem q45xRead12Ok : q45xRead12.Valid 3 Sample.phi :=
  (((Grid.certified1024.phi.slice (i:=178) (m:=1) (by decide +kernel)).append (Grid.certified256.phi.slice (i:=226) (m:=1) (by decide +kernel))).append (Grid.certified1024.phi.slice (i:=178) (m:=1) (by decide +kernel)))
private def q45xRead13 : Source := (((Grid.aux1024.dphi.slice 178 1).append 1 (Grid.aux256.dphi.slice 226 1)).append 2 (Grid.aux1024.dphi.slice 178 1))
private theorem q45xRead13Ok : q45xRead13.Valid 3 Sample.dphi :=
  (((Grid.certified1024.dphi.slice (i:=178) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=226) (m:=1) (by decide +kernel))).append (Grid.certified1024.dphi.slice (i:=178) (m:=1) (by decide +kernel)))
private def q45xRead14 : Source := (((Grid.aux1024.dphi.slice 179 1).append 1 (Grid.aux256.dphi.slice 227 1)).append 2 (Grid.aux1024.dphi.slice 179 1))
private theorem q45xRead14Ok : q45xRead14.Valid 3 Sample.dphi :=
  (((Grid.certified1024.dphi.slice (i:=179) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.slice (i:=227) (m:=1) (by decide +kernel))).append (Grid.certified1024.dphi.slice (i:=179) (m:=1) (by decide +kernel)))
private def q45xRead15 : Source := (((Grid.aux512.sinc.slice 49 1).append 1 (Grid.aux0.sinc.slice 81 1)).append 2 (Grid.aux512.sinc.slice 49 1))
private theorem q45xRead15Ok : q45xRead15.Valid 3 Sample.sinc :=
  (((Grid.certified512.sinc.slice (i:=49) (m:=1) (by decide +kernel)).append (Grid.certified0.sinc.slice (i:=81) (m:=1) (by decide +kernel))).append (Grid.certified512.sinc.slice (i:=49) (m:=1) (by decide +kernel)))
private def q45xRead16 : Source := (((Grid.aux1024.sinc.slice 179 1).append 1 (Grid.aux256.sinc.slice 227 1)).append 2 (Grid.aux1024.sinc.slice 179 1))
private theorem q45xRead16Ok : q45xRead16.Valid 3 Sample.sinc :=
  (((Grid.certified1024.sinc.slice (i:=179) (m:=1) (by decide +kernel)).append (Grid.certified256.sinc.slice (i:=227) (m:=1) (by decide +kernel))).append (Grid.certified1024.sinc.slice (i:=179) (m:=1) (by decide +kernel)))
private def q45xRead17 : Source := (((Grid.aux512.th.slice 49 1).append 1 (Grid.aux0.th.slice 81 1)).append 2 (Grid.aux512.th.slice 49 1))
private theorem q45xRead17Ok : q45xRead17.Valid 3 Sample.th :=
  (((Grid.certified512.th.slice (i:=49) (m:=1) (by decide +kernel)).append (Grid.certified0.th.slice (i:=81) (m:=1) (by decide +kernel))).append (Grid.certified512.th.slice (i:=49) (m:=1) (by decide +kernel)))
private def q45xRead18 : Source := (((Grid.aux1024.th.slice 179 1).append 1 (Grid.aux256.th.slice 227 1)).append 2 (Grid.aux1024.th.slice 179 1))
private theorem q45xRead18Ok : q45xRead18.Valid 3 Sample.th :=
  (((Grid.certified1024.th.slice (i:=179) (m:=1) (by decide +kernel)).append (Grid.certified256.th.slice (i:=227) (m:=1) (by decide +kernel))).append (Grid.certified1024.th.slice (i:=179) (m:=1) (by decide +kernel)))
private def q45xRead19 : Source := (((Grid.page18432.discount.slice 192 1).append 1 (Grid.page17920.discount.slice 128 1)).append 2 (Grid.page19456.discount.slice 128 1))
private theorem q45xRead19Ok : q45xRead19.Valid 3 Sample.v :=
  (((Grid.verified18432.1.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified17920.1.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.verified19456.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q45xRead20 : Source := (((Grid.page18432.price.slice 0 1).append 1 (Grid.page17408.price.slice 256 1)).append 2 (Grid.page18944.price.slice 256 1))
private theorem q45xRead20Ok : q45xRead20.Valid 3 Sample.U :=
  (((Grid.verified18432.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified17408.2.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified18944.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q45xRead21 : Source := ((Grid.page18432.price.pull 2 0x381).append 2 (Grid.page19968.price.slice 1 1))
private theorem q45xRead21Ok : q45xRead21.Valid 3 Sample.U :=
  ((Grid.verified18432.2.pullFull 2 0x381).append (Grid.verified19968.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q45xRead22 : Source := (((Grid.page18432.price.slice 192 1).append 1 (Grid.page17920.price.slice 128 1)).append 2 (Grid.page19456.price.slice 128 1))
private theorem q45xRead22Ok : q45xRead22.Valid 3 Sample.U :=
  (((Grid.verified18432.2.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified17920.2.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.verified19456.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q45xRead23 : Source := (((Grid.page18432.price.slice 193 1).append 1 (Grid.page17920.price.slice 129 1)).append 2 (Grid.page19456.price.slice 129 1))
private theorem q45xRead23Ok : q45xRead23.Valid 3 Sample.U :=
  (((Grid.verified18432.2.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.verified17920.2.slice (i:=129) (m:=1) (by decide +kernel))).append (Grid.verified19456.2.slice (i:=129) (m:=1) (by decide +kernel)))
private def q45xRead24 : Source := (((Grid.page512.discount.slice 131 1).append 1 (Grid.page0.discount.slice 405 1)).append 2 (Grid.page512.discount.slice 155 1))
private theorem q45xRead24Ok : q45xRead24.Valid 3 Sample.v :=
  (((Grid.verified512.1.slice (i:=131) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=405) (m:=1) (by decide +kernel))).append (Grid.verified512.1.slice (i:=155) (m:=1) (by decide +kernel)))
private def q45xRead25 : Source := (Grid.page0.discount.pull 3 0x160ae58)
private theorem q45xRead25Ok : q45xRead25.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x160ae58)
private def q45xRead26 : Source := (((Grid.page512.discount.slice 49 1).append 1 (Grid.page0.discount.slice 81 1)).append 2 (Grid.page512.discount.slice 49 1))
private theorem q45xRead26Ok : q45xRead26.Valid 3 Sample.v :=
  (((Grid.verified512.1.slice (i:=49) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=81) (m:=1) (by decide +kernel))).append (Grid.verified512.1.slice (i:=49) (m:=1) (by decide +kernel)))
private def q45xRead27 : Source := (((Grid.page1024.discount.slice 178 1).append 1 (Grid.page0.discount.slice 482 1)).append 2 (Grid.page1024.discount.slice 178 1))
private theorem q45xRead27Ok : q45xRead27.Valid 3 Sample.v :=
  (((Grid.verified1024.1.slice (i:=178) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=482) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=178) (m:=1) (by decide +kernel)))
private def q45xRead28 : Source := (((Grid.page512.discount.slice 251 1).append 1 (Grid.page0.discount.slice 281 1)).append 2 (Grid.page512.discount.slice 256 1))
private theorem q45xRead28Ok : q45xRead28.Valid 3 Sample.v :=
  (((Grid.verified512.1.slice (i:=251) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=281) (m:=1) (by decide +kernel))).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q45xRead29 : Source := (((Grid.page1536.discount.slice 331 1).append 1 (Grid.page512.discount.slice 399 1)).append 2 (Grid.page1536.discount.slice 356 1))
private theorem q45xRead29Ok : q45xRead29.Valid 3 Sample.v :=
  (((Grid.verified1536.1.slice (i:=331) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=399) (m:=1) (by decide +kernel))).append (Grid.verified1536.1.slice (i:=356) (m:=1) (by decide +kernel)))
def q45xInput : Cubes := ⟨⟨⟨packedWord(3,39,288235117795606528,0x180000000000000000003000000000),true⟩,⟨packedWord(3,39,288235323954036736,0x180000000000000000001800000000),true⟩⟩,⟨⟨packedWord(3,0,288230398141944299,0x0),true⟩,⟨packedWord(3,0,288230409137060578,0x0),true⟩⟩,⟨⟨packedWord(3,43,288231475663339520,0x176f8000000000000000005dbe0000000),true⟩,⟨packedWord(3,43,288234696620376064,0x176f8000000000000000005dbe0000000),true⟩⟩,⟨⟨packedWord(3,0,288231475663339520,0x0),true⟩,⟨packedWord(3,0,288256764430778368,0x0),true⟩⟩⟩
def q45xLeaf : LeafData := ⟨⟨⟨q45xRead1,q45xRead2⟩,⟨⟨packedWord(3,29,288230386889129984,0x4000000000000010000000),true⟩,⟨q45xRead3,q45xRead4⟩⟩,⟨⟨packedWord(3,31,288232300565495808,0x180000000000000040000000),true⟩,⟨q45xRead5,q45xRead6⟩⟩,⟨packedWord(3,0,288267026539303477,0x0),packedWord(3,0,288285351733101845,0x0)⟩,⟨q45xRead7,q45xRead8⟩,⟨⟨q45xRead9,⟨q45xRead10,q45xRead11⟩⟩,⟨q45xRead12,⟨q45xRead13,q45xRead14⟩⟩⟩,⟨q45xRead15,q45xRead16⟩,⟨q45xRead17,q45xRead18⟩,⟨⟨packedWord(3,26,288231475747675516,0xd918743cbc8cc),packedWord(3,27,288231475831148987,0x272e45848d4bb4)⟩,⟨packedWord(3,36,288248519322033808,0xb7164cc2c0000000000bccf5c46),packedWord(3,37,288257684415056917,0x48271ab62435c7e62c8000000000)⟩,⟨packedWord(3,38,288230488480537907,0x9bfb7a564c000000000),packedWord(3,40,288230536456389874,0xdaad18bb0e0000000000)⟩,⟨packedWord(3,26,288231464695749215,0x9b2213a40bce9),true⟩,⟨packedWord(3,40,288231917295891092,0xcf1336db2d0000000000cf1336db2d),true⟩⟩⟩,⟨⟨q45xRead19,none⟩,⟨⟨q45xRead20,q45xRead21⟩,⟨q45xRead22,q45xRead23⟩,q45xRead24,q45xRead25,⟨packedWord(3,32,288231484122802972,0xe7fe97faa56ffb06),packedWord(3,33,288231485883617714,0x231de689e7f0ab5aa)⟩,⟨packedWord(3,37,288233040493493564,0x767c86f724000000000f8b633da7),packedWord(3,37,288233040494784819,0x767c8eabf4000000000f8b643d99)⟩,⟨packedWord(3,37,288233107256576153,0x6af07413900000000007383510d8),packedWord(3,37,288233107257932931,0x6af07b2fa80000000007383589df)⟩⟩,⟨⟨packedWord(3,38,288230488480537907,0x9bfb7a564c000000000),packedWord(3,40,288230536456389874,0xdaad18bb0e0000000000),packedWord(3,39,288230508247261551,0x248e0da05b0000000000),packedWord(3,39,288230508247261552,0x248e0da05b0000000000)⟩,⟨packedWord(3,37,288231226081531069,0x3e3aa23dea000000000),packedWord(3,37,288231343029267067,0x33b92ca102000000000),packedWord(3,37,288231286275491171,0x3a792884b4000000000),packedWord(3,37,288231286275491172,0x3a792884b4000000000)⟩,⟨packedWord(3,35,288231393841063837,0x1694e74f900000000030db7de7f),packedWord(3,35,288231406956125219,0x132226b3180000000015983e019),packedWord(3,35,288231400663850222,0x14cbcee878000000002275ecdc4),packedWord(3,35,288231400663850223,0x14cbcee878000000002275ecdc4)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,36,288231367829727978,0x3f00652bfc4d395b54000000000),packedWord(3,36,288231404331656412,0x3de7a8f09dcba8ccfe000000000),packedWord(3,36,288231386516277921,0x40dc24301d4855cc7d000000000),packedWord(3,36,288231386516277922,0x40dc24301d4855cc7d000000000)⟩⟩,⟨packedWord(3,37,288233040493493564,0x767c86f724000000000f8b633da7),packedWord(3,37,288233107257932931,0x6af07b2fa80000000007383589df),packedWord(3,37,288233074672027741,0x70aa56adbc000000000b3e030e7d),packedWord(3,37,288233074672027742,0x70aa56adbc000000000b3e030e7d)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨⟨packedWord(3,0,288267026539303477,0x0),packedWord(3,0,288285351733101845,0x0),packedWord(3,0,288274356616823424,0x0),packedWord(3,0,288274356616823425,0x0)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q45xLeafValid : q45xLeaf.Valid 3 := ⟨⟨⟨q45xRead1Ok,q45xRead2Ok⟩,⟨q45xRead3Ok,q45xRead4Ok⟩,⟨q45xRead5Ok,q45xRead6Ok⟩,⟨q45xRead7Ok,q45xRead8Ok⟩,⟨⟨q45xRead9Ok,⟨q45xRead10Ok,q45xRead11Ok⟩⟩,⟨q45xRead12Ok,⟨q45xRead13Ok,q45xRead14Ok⟩⟩⟩,⟨q45xRead15Ok,q45xRead16Ok⟩,⟨q45xRead17Ok,q45xRead18Ok⟩⟩,⟨⟨q45xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q45xRead20Ok,q45xRead21Ok⟩,⟨q45xRead22Ok,q45xRead23Ok⟩,q45xRead24Ok,q45xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q45xPay : BasicRead := ⟨⟨q45xRead26,q45xRead27⟩,⟨q45xRead28,q45xRead29⟩,(.right ⟨packedWord(3,43,288245294888917146,0x13a758c0e05800000000002862093c64e),packedWord(3,43,288249006718292616,0x185609be8da00000000000107ece4347c)⟩ ⟨⟨packedWord(3,37,288233040493493564,0x767c86f724000000000f8b633da7),packedWord(3,37,288233107257932931,0x6af07b2fa80000000007383589df)⟩,⟨packedWord(3,36,288230406683338957,0xa341c83a30e8137d82),packedWord(3,39,288230436391069800,0x553f0c9e20de65715f8000000000)⟩⟩),⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩⟩
theorem q45xPayValid : q45xPay.Valid 3 := ⟨⟨q45xRead26Ok,q45xRead27Ok⟩,⟨q45xRead28Ok,q45xRead29Ok⟩⟩
theorem q45xCheck : Mixed.ExactPayment.basic q45xLeaf 3 pMiddleThree .post q45xInput q45xPay = true := by decide +kernel
theorem q45xDone  : Solved pMiddleThree .post 1 3 q45xInput := Mixed.ExactPayment.basic_sound q45xLeafValid q45xPayValid q45xCheck
end FreeOrder.FullInfo.Packed.GenThreePost
