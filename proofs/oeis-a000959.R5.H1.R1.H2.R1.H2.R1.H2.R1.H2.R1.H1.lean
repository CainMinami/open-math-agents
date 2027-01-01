import OMAReductions.R_oeis_a000959_R5_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Check the first 3995 entries of Ulam's sieve by evaluating the first
510 stages with the claimed thresholds. The thresholds are themselves
verified inductively. Thereafter the relevant positions are fixed.

Use 16-bit lanes for the positive parts of differences, as in my A365938
proof. The unmodified lucky sequence agrees with b 2 from index 3.
Row 47 is binary there throughout the required window. Thus the first
46 terms of the diagonal sum already suffice, by the triangle inequality.
-/
namespace Lucky
open OMA.S_oeis_a000959 OMA.R_oeis_a000959_R5_H1_R1

private def dig (x i : ℕ) := x / 65536^i % 65536
private def table : ℕ := 0xa347a341a33fa335a333a30fa303a2ffa2f9a2f3a2eba2e1a2dba2cda2c3a2b7a2b5a2a3a29fa28da27ba25ba24fa245a243a239a237a21fa20da203a1fda1f7a1dfa1d1a1cda1b9a1b3a1a7a19da195a185a17da173a167a161a15ba14fa147a141a13da11fa11da113a0e7a0e1a0dda0c9a0bfa0a1a09fa093a08da081a05fa053a045a041a03fa035a027a021a017a015a0039fe59fe19fdb9fd99fcf9faf9f9d9f979f919f859f7f9f799f6f9f639f5d9f3f9f3d9f399f319f2b9f279f199f099f039efd9edf9ed99ea19e9b9e959e919e719e6b9e499e439e1f9e1d9e179e0b9e079e059e019dff9dd79dd59dcf9dc99dc59db19da19d9f9d8f9d8d9d839d819d759d5f9d519d419d399d279d219d179d0f9d099d059d039ce79ce59ce19cd99cd39ccd9cb59ca59c939c859c7b9c699c5d9c459c339c2b9c1f9c159c139c099bfb9be59bdf9bd39bd19bcb9bb99bb59ba99ba19b9d9b979b919b799b739b679b599b499b3d9b359b299b1f9b199b0d9af99ae19adb9ad59ad19acb9abf9ab99ab79aa59aa19a9b9a959a939a8f9a819a599a539a399a339a279a1b9a1199f999f399db99c799c199bb99b1999999939985997f99759973996799619951994399199909990398f798e398df98d398cb98b598a1989b989598859883985f984d984998379825981f980d980b9805980197db97d797c597c397b797a5979f979b978f978d97879783977b977797719765975f975d9751974b973997339727971d970596fd96e596e196df96d396c796b596a3969f9687967f9667965196499643963d96379627962196159609960195fd95f795f595d395d195c595b595af95a995a395a1957f957995679565954d9541952995179505950194f394e994e794d194b394ab949994959493948f947194659451944b944794459435943394159411940593df93db93d593c993b793b593b193a9939d93799375937393699361935b9349933f93399333931f930392f592df92dd92d192c192ad929d929b929792919285928392779273925b924f9247923d923b92139211920d920791fb91f591e191db91c591a791a5919f9193918f918791779163915f9153914b91419129910990fd90e790e190df90d990d590d390cd90bb90b7909f9097909390859081907b9063905b904f902b90279021901b900d8ff78fe58fdd8fd98fd78fc58f9b8f978f858f7d8f718f6b8f538f4f8f498f478f438f418f3d8f198f0b8f078f058f018efb8ee78edd8ed18ec58ec38ebd8eb18ea18e958e938e878e818e758e638e4d8e4b8e478e418e3f8e358e1d8e178e158e098dff8deb8de58ddf8dd58dc98db58db18da58d9f8d998d878d758d6d8d5b8d4f8d498d458d378d338d278d218d138d038cf78cf58ce38cd38ccb8cc78cc58cb98ca38c858c7d8c778c678c658c4f8c4d8c498c298c1f8c138c078bf98be98bd78b9f8b898b818b7d8b7b8b778b758b638b598b3b8b298b1b8b178b118b038af98aeb8ae58adb8ad38ab78a9d8a998a858a818a7b8a798a738a638a5d8a5b8a558a518a438a3f8a158a0f8a038a0189f589e589d789a18997899589858983897d89678961895f89538949894189378929891f8913890588ff88f588e188db88c388b3889b8895888d888788658863885d884b88478845883b8839880587fd87f987f787e187d987cf87c987c387b187a587a3879f879d8799877f875d8751874f873f873d8739872b8727870d870986fd86d186cb86c786c186bb86b586a9869d86958691868386778661865f86538649863d8637863586138611860185f585e985d585d185b985a585a185998595858f8587857b857185538551854d8541853b85398533852d8511850584eb84e584d584d384c984c784c384bb84b584a9849d849784858475847384698467845d8445843f8433842d842b8415840d83f583e983dd83b983b583a9839783898379836d8361834f83438341833b831f8319830d8305830182f582d782c382b982b782a5829f829b8299828f828382658263825f8253824582398235822f8221821d8211820981f981e181df81d581c181bb81b581a5819f819d81918181817f81758161815d8155815181438137812b81158109810380fd80fb80e580d980cd80c180a9809b809780958079806b806580618055804d8041803d803b80238019800780017ff97fe97fdb7fd77fc97fab7f997f837f817f7d7f7b7f657f5f7f5d7f537f517f417f3b7f337f217f1b7f157efd7ee17ed37ec97ec77eb17ea37e977e937e8d7e877e817e757e497e457e377e1f7e157e0f7e0d7e097df77df57de57ddf7dc57db37dad7d917d857d797d777d737d657d617d4f7d4d7d377d357d297d137d0d7d0b7d057cf57ce97ce77ce37cdd7cd17cc97cb77c9f7c957c8f7c877c7d7c777c697c5f7c477c3f7c397c2d7c1d7c157c0b7bf97beb7be17bd57bd37bc17b997b977b917b817b7b7b557b397b2b7b1b7b037b017add7ad97acd7ac57ac17ab37aad7aa37a9d7a9b7a977a957a837a6d7a677a537a4f7a477a3d7a1f7a1d7a177a137a117a077a0579ff79f579e779d779d579ab79a779a1799f7983797779757969795f795d794b793f79397935792d791b7917791578f978e578e178df78c778c378b578a5789d78997897788d78817875786178577849784578397837782d7821781b780777df77d977bb77b37789777d77677765775f7753774f774d77497741773b77297723771f770d770b7707770176e776dd76cb76c976bd76b376a576a1769f768176777669765f76537651764176397635762d7623762176177615761175ff75e575d375cf75a975a375977587757b75797573756d7545753d752b752575157513750774fd74e574d974d174c574b574a9749b7497749574857477746d745f745b74557453743d743774197413740d740173f973ed73e173dd73db73d573b973b773ad73ab739f739b73957389737b735f735d7351734d734b73397335732f732d7321731b7311730b72fd72e572cf72bb72a5729d729172877285727f726f72677263726172457237721572137209720171f771e571dd71d771d171c771c171b971a771a371a17189717f7179716b71677161714d71437141713d713b712971237117710570fb70f970e970db70d770c570c370b970b770ab70a5709b7099708f70837081707d70777063705d7057703f7023701d701170056fdf6fd96fbd6fb16fa56f996f936f6d6f616f5d6f436f336f2b6f156f136f0d6f016ef56ee96ed76ecd6ec76ebf6eb36ea96ea16e976e856e556e4f6e496e2b6e236e1f6e076e016ded6de36de16ddb6dd76dc96dc56db96db76db36da76da56d876d7b6d776d756d476d3b6d396d2f6d0b6d096ce76cdf6cd36ccf6cc76cb76cb56ca56c9f6c9d6c916c876c756c6d6c676c5d6c3f6c396c2d6c2b6c136c0f6bf76bd36bcd6bcb6bc16ba96b956b8b6b776b6d6b656b616b5b6b556b536b4d6b416b3d6b2b6b236b196b176b116b016afb6ae36add6ad56ac56ac36abd6ab96ab36aad6aa56a936a876a816a656a516a476a456a416a3f6a3b6a356a156a0569e169d969d569d369c769c369b769b5699f699d69996997699369856981697f69796975693f6937692d692b6921691b6919690d6903690168df68dd68d968b568ad689d68856883687d686d68676861685f684f68496847683b68296823681f68196811680567f967e767e367c567b967b367a567a1679b67896763674d673f672d6729671d671166fd66f766eb66e766cf66c966bd66b766b566a96697668b6675666d666966676661664366396637662b66256607660365fb65f765e565d765b965b365a9659b65976595658365796573656b6567655365496543653d653565256513650564ff64f564ed64e964dd64db64d764cb64ad64ab649f649964896457644d64476439642f642d64176415640b63f963f763ed63e163df63d963cd63b5639f63996391638b63856375636f6361635763516345632d6321630362fd62f762e562dd62cd62c762c562af62a762956289627f627d6271626562616253624f62476241623b6229621f621d6213620b620761e761e161c961bd61b961b7619f61996183617d61776165614d614b613f612d612961216117610b60ff60fd60eb60e560d560cf60c360bb60b760a560a3609d6099609760876085605d6057604960456043603f603d6039602b601b600f60095ffd5ffb5fd35fcb5fb35fa15f835f7f5f6d5f675f555f535f4d5f435f3d5f2b5f175f0d5f0b5f075f015ef55eed5ee15edd5ed55ec55ebf5eb75ead5e995e955e775e755e575e515e455e415e395e355e095e055de55de15dd95dcf5dcd5db75da55da35d9d5d995d935d915d875d795d755d6f5d695d555d515d495d315d2b5d1b5d155d075cfd5cf75ce55cdf5cd75ca95c9d5c955c895c7d5c775c615c3d5c375c195c135c115c0d5c0b5bff5bed5be95be35bdb5bcb5bb75bad5ba15b9b5b995b955b835b7d5b7b5b655b515b4d5b455b415b3b5b395b2f5b2d5b1b5b0f5aff5afd5ae75ae55aa55a9f5a995a975a855a815a7b5a695a615a455a3d5a375a315a2b5a1b5a155a0159fd59f759df59d759cb59c559bf59b959b559ad59a959a3599d5989597f596d59655961595f595559475943593b5937592b5917590b5907590558fb58d758b758ad58a1589f589b587b586558635859584b5845583f583b58395829581b580557ff57fd57f957eb57e757cf57c957c757bd57a5579f5791578b5781577f576d5769576357615743573d57375721570956fd56d756d356d156b556a956a156975695568b5683566d566756615653564f564d5647563b56175613560155f955e955e355cf55c555ad55ab55a755a5559b559955895583557d556b55575551553b551b550b54ff54fd54f754eb54e754d954d554cd54c754bd54b7549f54975475546f546d5469545d54575443543f542d5421541b5419540153fb53e353df53dd53cd53cb53c553b953ad53a353a1539d5385537d536153595353534f5343533d533b5307530552ef52e752db52d552cf52c952c552b952b752b152a1529b52935289527b527752535251523f523b523952335223521d5217521551ff51e551df51d951cd51c951bb51a951a351995197518b517b516d51675163516151575155514b5145513d513951255121511b5115510350fd50fb50e950d950c750b950a950855083507d506b5067506550535047503b501f501d500750054ffb4fed4fe74fe14fdd4fc94fb34fad4fa14f9b4f934f874f834f814f7d4f754f5f4f534f474f2f4f214f1d4f034ef74eeb4ee54ed94ed54ec94eb74eb54ea54e994e874e854e794e754e6d4e674e634e4b4e314e2d4e254e194e0d4dfb4de34dd94dd14dcd4db54da34d9d4d954d8b4d714d5f4d4f4d474d3d4d3b4d374d2b4d174d134d0d4d0b4d074cff4cfb4cf94ced4ce74ccb4cc94cad4cab4c9f4c994c934c7d4c7b4c5f4c574c4d4c414c2f4c174c154c0b4bff4beb4bd94bd34bcd4bc34bbd4bab4ba54ba34b9d4b974b934b8d4b854b814b7f4b7b4b6d4b554b454b3f4b3d4b254b194b074afd4afb4ae54ad94ad74ad34ad14abb4ab54aaf4aa94a894a6b4a594a494a474a414a2b4a234a1f4a194a174a0749ff49f949e349bf49b949b749a549a149954989498349814963495f49594957494d49474945493b49394923491d491b490548f948e548df48cf48c948bd48bb48b748a5489f489d486f4867485b48514845483f483d482b48254821481b4813480d480947e947e347df47dd47cd47c7479d478b477f4777476d476b47674755474d473d4723471f4713470d470b470546ff46f946e946e746e346e146cf46cb46a746a5469346874681467b4669466346574651464d46474639462d461b4617460f460545f945e545db45d345bb45a545934585457b4575456f45694567455545494545453d45314527451f4519450d450744d944d344b544ad449d449b448b4489447f4477446d4459444d4441443b4437442f44194417440143f943ef43ed43d743cf43cb43bd43b743b143a143994387438343654363434d43474345433f433b4339431d4315430542ff42e742e542df42db42cf42bd42bb42a5429d4297428b427b42794273426942634255424b4249423f423d42394233422b422542194215421341fd41e341df41cd41bb41b9419b419741854183417d416b41554143413d41254119411140ff40fb40ed40e940e740e340cf40bd40ad409b4089407b406b405f405940534041403f402f402d4021401d400b4009400540033ffd3fed3fe73fe13fd53fcd3fc93fb53fa93f9f3f973f933f8b3f7f3f753f6d3f633f553f4b3f453f433f3f3f193f073ee53edf3ed13ecd3eb93eb53eaf3ead3e973e893e833e793e6d3e673e613e533e433e373e2f3e233e1d3e133e0b3e073def3de73de33ddb3dcb3dc93dbd3db13da73d9b3d933d773d653d513d4d3d3b3d393d2d3d273d1d3cf93ced3ce13cd93cd53ccf3cbb3cb73cab3ca33c9f3c973c813c7f3c793c6f3c6d3c613c553c393c253c193c153c133bfb3be53bd13bc53bbb3ba73b9d3b9b3b973b8f3b853b833b7f3b7d3b713b6d3b653b593b553b533b4f3b473b413b3d3b253b1d3b193b113b053aff3ae93ae13add3ad73ad13ac93ab73ab13aa13a9f3a9b3a953a813a7d3a633a5f3a573a533a4b3a473a393a333a233a213a1b39f939e139cd39c939c139bb39b739a3399f399d398b3981397b397939633961394b39453921390f39093907390338fb38e538cd38cb38bb38b938a9389d389b3889387d38793871386b38673865385b38533847383b381f3811380d380b37fb37ed37e937e337d537cf37c937ad37a737a53795378937833781377d377737693765376337533739372737233721370f370b36ff36f936eb36e536e136d936d536d336cf36c136b736ab36853681367b36693649364536313625361b36193609360735fd35eb35e935bf35af35ad35a9359d359b358b357f357d3571356d355935413529351f3513350d350734ff34ef34e134dd34db34d734cf34cb34c934b134ad34a1349934833481346b344b343b3433342f342334213417340f340b340533fd33ed33e533e133df33d933d333bd33bb33a3339f33993393337b3379336f3355334f33493345333f333d3339331b33153307330132fd32e532e332dd32d332d132c732bf32a932a1329d32973289327d326b32673255324d3243323d3213320d320131ff31ed31e931db31d731c531bf31b931a731a5319b31873181316b316931653157314d3141313f312d312331173109310330ff30e730d330cf30c730c130a93093308b3081307b306f3067305b3055304b30453031302d3021301f301b3013300d30072ffd2feb2fe92fd32fcd2fbf2faf2fa92fa12f852f832f7f2f772f6d2f6b2f652f592f552f472f412f2f2f252f1f2f192f112ef92eef2ee72edb2ed72eb92eb72eb12ea72e992e932e872e6f2e652e592e4d2e472e452e3b2e392e332e2f2e272e232e1b2e152e052df92dd32dcd2dc92dbb2d9f2d9d2d932d8b2d7b2d792d6d2d672d612d4f2d3f2d3d2d392d152d132d0f2d092d012ce32cdf2cd72cd32caf2cad2ca32ca12c9b2c8f2c832c7f2c7d2c712c6d2c6b2c4f2c4d2c3b2c252c192c132c052bff2bfb2bef2bed2be72bdb2bd72bd12bc52bbd2bb92bad2ba52b9b2b952b812b692b592b532b512b452b412b332b2f2b272b092b032afd2ae12adf2ad52ac92ac12aab2aa92a9f2a9d2a972a8b2a812a792a612a5b2a392a2d2a252a212a152a072a032a0129fb29eb29e529e329bb29af29a3299d299b298b2971296d29672965295b2959294f29492943293b29252923291d290d290b290528e728dd28db28cb28c928bf28b128ab289f2893287d287b28652851284d284b28472833282728232815280f27ff27ed27d527d327cf27bd27a927a527a3279f2793278d2785277f276f27692767276327572755274b27432739272127192713270f270d2703270126fb26e926e526d126c726bb26a7269b2671266d26552653264f26492643263d263b262f26192617260525ff25e725db25d725cb25bf25bd25b125ab259f25992595258d255f25592553254d254b25472541253f251d250f250b2509250324ff24f124eb24e124d524cf24cd24c124bb24b724ab249d2485247b247324632457244b2445243d24392433242524212413240f240723fd23fb23dd23d923bf23b923b323af23a323a1239d239b237d2379237323712367236523492347233123252323231d23132311230122fb22f322e922e322d122bf22a722a5228922832281227d227b2269226522592253224522412235220f21eb21e121d521cf21c721c121bd21bb21a921a3219d2199218d21872181217f21692167215b21572143212d2127211f211b21192113210120fd20e520dd20d920bb20af20ad20a7209b208b2085206b2061205b204d20472041203d20292023201f201d20011fff1fef1fed1fe91fe11fd71fcb1fc31fbf1fad1fab1f991f951f891f871f6f1f651f4d1f471f451f411f231f211f1b1f0f1f0b1f031ef91ef11eed1ee51edb1ed91ecd1ec91eaf1e9d1e991e931e851e7b1e791e731e6f1e631e4b1e391e251e1f1e151e091e071dfd1ddd1dd71dd11dcd1db91db31da91da71da11d971d8f1d8b1d7f1d7d1d6d1d6b1d531d4f1d4d1d411d2f1d231d171d131d0d1d0b1cfb1ced1ce91ce31cd11ccb1cbf1cbd1cb11cad1cab1ca51c991c8f1c831c7d1c6f1c511c4d1c451c411c3f1c2f1c271c1d1c1b1c171c0f1c051c031bff1bf11bdf1bd91bc71bbd1baf1ba91ba51b9d1b871b851b811b7b1b611b5b1b571b491b451b271b191b151b131b091b031afd1aeb1ae31ad71ad31ac11ab91a851a831a7f1a6d1a6b1a651a611a5b1a591a551a4d1a431a3b1a251a1f1a171a0d1a0b1a071a0519e719e119dd19c919ad19a7199f1999198d19871983197b19691965194d194b1947193f192f19231921191b190f190b18ff18f118eb18e518e118df18db18d318cf18c918bb18a5189d18871881187f186d18691863185d1855184318331821181f1813180f180317fd17eb17e317df17cd17bf17ad17a717a1178f17831779176d1767175917551753174f174d17471723171917171711170d1705170116fb16ed16db16cf16c916c316b916b116ab168916871683167b166916571651164b1645163b162f16291627161d161716111609160515f115ed15df15d915d515d315c915c115b715af15ab1597158b157f1573156f15611557154f154915391533152b152115091503150114fb14df14dd14d714cd14b314af14ad14a3149d148b148514731471146d1461145b1447143d143b14311425141f141d14131411140713ef13e113bd13b913b313b113a5139b138f138913871381137d137b137113691365136313571341131d13171311130312ff12f312eb12e712e512e112d312cd12c912c112bd12a5129f129912851275126d1269125b12571243123f1237122d122712251215120f120d1203120111eb11dd11d911d711d111c711bb11a911a7119d118f118511831171116d1167115b1159114f113d112f1125111f1119110b10ef10e910e110db10bf10bd10ad10a710a1109f109b108d1083106f106b10691063105d1053104d1045104110231021100b10090fff0ff10fe50fdf0fcd0fc90fc30fc10fb70faf0fa30f9f0f970f8d0f870f810f730f6f0f670f5b0f4b0f450f390f330f310f270f210f190f090f070f030ee30ed30ed10ecd0ec50ebb0eb30ea90ea30e8f0e890e850e7d0e710e670e650e5b0e550e4f0e4d0e470e310e290e250e1d0e170e130e0d0e0b0dfb0df30ded0de70db30dab0da70da10d9f0d990d950d890d7d0d7b0d6f0d690d630d530d510d4d0d4b0d350d230d1b0d170d0b0cfd0cf10ceb0ce50ce10cd90cbd0cbb0cab0ca30c9d0c970c8d0c7f0c730c6f0c670c630c5b0c510c3d0c330c310c270c250c1b0c190c130c030c010bef0be90bdf0bdd0bd70bd30bbf0bbb0ba70ba10b9d0b9b0b910b890b7f0b6b0b610b590b550b530b470b3d0b230b1d0b190b130b0b0b070b050b010aff0aed0ae30ae10add0ad50acb0ac30aa50a9b0a890a810a6f0a6b0a650a5d0a590a570a4b0a410a2f0a270a210a1d0a1b0a0f0a0b0a0309fd09f109df09db09cf09c909bd09bb09af09a909a3099d098d0987097b0973096f096909670963095b094b093d09330927091f0913090d090708fd08eb08e908e508df08d108cd08cb08bf08ad08a908a708a308a1088b087d08730855084f084d084908430841082f08250823081f08130811080b080507ef07e707e307d107cb07c307bf07b907ad07ab07a707990795078d07830781077b076b07650757074d0741072f072907270723071b07110709070506f106ed06eb06e706e506d506c906c306bb06af06a906a5069d068b067f067b066d06690667064b063f063d06330631062b0627061f061b0609060705fd05ef05df05dd05d905d705d305cd05c105bf05b305af05a1059b058b058905790573056d056b05590555054d053b0531052b051d0517050b0505050104fb04ef04ed04e304e104dd04d104cf04c304b904b304b104ad04a5049f049b048f0483047b0463045d04530451044d04470445043f0421041d0411040f040503ff03fd03f303f103e503e103df03d503d303cf03c103bd03a903a503a3039f039d03870381037f037503730369036303570349033f03370333032503210313030d0309030102e902e502e302df02d902d702d302cd02bb02b502ad02a702a1028f028b02850283027f0277026d026b026702650259024f024702430241022f0229021d0219021702110207020501ff01ef01e901e701e301dd01db01cf01c301b101ad01ab01a5019f0199018f018901870181016f01690165015d0153014b01470141013f0133012f01290121011d011b0111010b0105010300f100ed00eb00e700df00db00d300cd00c900c300c100bd00ab00a900a3009f0097008d008700850081007f0073006f00690063005d0057004f004b004900450043003f00330031002b00250021001f00190015000f000d0009000700030001
private def L (i : ℕ) := dig table i

private def sieve : ℕ → ℕ → ℕ
  | 0 => fun i => 2*i + 1
  | k+1 => fun i => sieve k (i + i/(L (k+1)-1))

private def Slice (s n : ℕ) : Prop :=
  ∀ i : Fin n, sieve 510 (s+i.val) = L (s+i.val)

private lemma pair {s : ℕ} (a b : ℕ) (u : Slice s a) (v : Slice (s+a) b) :
    Slice s (a+b) := by
  intro i
  by_cases h : i.val < a
  · exact u ⟨i.val, h⟩
  · have t := v ⟨i.val-a, by omega⟩
    simp only [show s+a+(i.val-a) = s+i.val by omega] at t
    exact t

private lemma band (x y i : ℕ) :
    dig (x &&& y) i = dig x i &&& dig y i := by
  have E (a : ℕ) : dig a i = (a >>> (16*i)) % 2^16 := by
    rw [Nat.shiftRight_eq_div_pow, pow_mul]; rfl
  rw [E, E, E, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

private lemma lanes {x y z i : ℕ} (h : z ≤ x+y)
    (bounds : ∀ j ≤ i, dig z j ≤ dig x j + dig y j ∧
      dig x j + dig y j < dig z j + 65536) :
    dig (x+y-z) i = dig x i + dig y i - dig z i := by
  let w := x+y-z
  have carry (j : ℕ) (hj : j ≤ i) :
      w / 65536^j + z / 65536^j = x / 65536^j + y / 65536^j := by
    induction j with
    | zero => simp [w,Nat.sub_add_cancel h]
    | succ j ih =>
      have e := ih (by omega)
      have b := bounds j (by omega)
      unfold dig at b
      simp only [pow_succ, ← Nat.div_div_eq_div_mul]
      omega
  have e := carry i le_rfl
  have b := bounds i le_rfl
  change dig w i = _
  unfold dig at *
  omega

private def top := 65536^3994
private def rep (k : ℕ) := (65536^k - 1)/65535
private def high := rep 3995 * 32768
private def ones := rep 3994

private lemma drop_one (x i : ℕ) : dig (x/65536) i = dig x (i+1) := by
  simp only [dig, pow_succ', Nat.div_div_eq_div_mul]


private lemma recRep (k : ℕ) : rep (k+1) = 1 + 65536 * rep k := by
  have aux (n : ℕ) : 65536^n = 1 + 65535 * rep n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have e : rep (n+1) = 1 + 65536 * rep n := by
        unfold rep at ⊢
        rw [pow_succ, ih]
        unfold rep
        omega
      rw [pow_succ, ih, e]
      ring
  have h := aux (k+1)
  rw [pow_succ,aux k] at h
  omega

private lemma repeatDigit (v n i : ℕ) (hv : v < 65536) (hi : i < n) :
    dig (rep n * v) i = v := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [recRep,add_mul,one_mul,mul_assoc]
    cases i with
    | zero => simp [dig, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    | succ i =>
      rw [← drop_one, Nat.add_mul_div_left _ _ (by decide : 0 < 65536),
        Nat.div_eq_of_lt hv, zero_add]
      exact ih i (by omega)

private lemma topZero (i : ℕ) (hi : i < 3994) : dig top i = 0 := by
  have hd : 65536^i*65536 ∣ top := by rw [← pow_succ]; exact pow_dvd_pow _ hi
  rw [dig, ← Nat.mod_mul_right_div_self, Nat.mod_eq_zero_of_dvd hd, Nat.zero_div]

private lemma constants : ∀ i : Fin 3994, dig high i = 32768 ∧
    dig top i = 0 ∧ dig ones i = 1 := by
  intro i
  unfold high ones
  exact ⟨repeatDigit 32768 3995 i (by decide) (by omega), topZero i i.isLt,
    by simpa only [mul_one] using repeatDigit 1 3994 i (by decide) i.isLt⟩

private def lanePos (d : ℕ) :=
  d &&& (top + (d &&& high) - (d/32768 &&& ones))

private lemma bit (d i : ℕ) (hi : i < 3994) :
    dig (d/32768 &&& ones) i = dig d i / 32768 := by
  rw [band, (constants ⟨i,hi⟩).2.2, Nat.and_one_is_mod]
  unfold dig
  rw [Nat.div_div_eq_div_mul, mul_comm 32768, ← Nat.div_div_eq_div_mul,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 65536)]
  exact (Nat.mod_mul_right_div_self _ 32768 2).symm

private lemma highBit (d i : ℕ) (hi : i < 3994) :
    dig (d &&& high) i = dig d i / 32768 * 32768 := by
  rw [band, (constants ⟨i,hi⟩).1]
  change dig d i &&& 2^15 = _
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  have lt : dig d i < 65536 := Nat.mod_lt _ (by decide)
  by_cases e : dig d i < 32768
  · rw [show dig d i / 2^15 = 0 by omega, show dig d i / 32768 = 0 by omega]; rfl
  · rw [show dig d i / 2^15 = 1 by omega, show dig d i / 32768 = 1 by omega]; rfl

private lemma pos_ok (d i : ℕ) (hi : i < 3994) :
    dig (lanePos d) i = dig d i - 32768 := by
  have h : d/32768 &&& ones ≤ top + (d &&& high) :=
    Nat.and_le_right.trans ((by decide +kernel : ones ≤ top).trans (Nat.le_add_right _ _))
  have b (j : ℕ) (hj : j ≤ i) :
      dig (d/32768 &&& ones) j ≤ dig top j + dig (d &&& high) j ∧
      dig top j + dig (d &&& high) j < dig (d/32768 &&& ones) j + 65536 := by
    have l := hj.trans_lt hi
    rw [bit d j l, highBit d j l, (constants ⟨j,l⟩).2.1]
    have lt : dig d j < 65536 := Nat.mod_lt _ (by decide)
    omega
  rw [lanePos, band, lanes h b, highBit d i hi, bit d i hi, (constants ⟨i,hi⟩).2.1]
  have lt : dig d i < 65536 := Nat.mod_lt _ (by decide)
  by_cases e : dig d i < 32768
  · rw [show dig d i / 32768 = 0 by omega, Nat.sub_eq_zero_of_le e.le]; simp
  · rw [show dig d i / 32768 = 1 by omega]
    change dig d i &&& (2^15 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega

private def subRow (x y : ℕ) := lanePos (high + x - y%top)
private def nextRow (x : ℕ) := subRow (x/65536) x + subRow x (x/65536)

private lemma trim (x i : ℕ) (hi : i < 3994) : dig (x%top) i = dig x i := by
  unfold dig
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x,
    Nat.mod_mod_of_dvd _ (show 65536^i * 65536 ∣ top by
      rw [← pow_succ]; exact pow_dvd_pow _ hi)]

private lemma sub_ok (x y i : ℕ) (hi : i < 3994)
    (hx : ∀ j ≤ i, dig x j < 32768) (hy : ∀ j ≤ i, dig y j < 32768) :
    dig (subRow x y) i = dig x i - dig y i := by
  have h : y%top ≤ high + x :=
    (Nat.mod_lt y (by decide +kernel : 0 < top)).le.trans
      ((by decide +kernel : top ≤ high).trans (Nat.le_add_right _ _))
  have b (j : ℕ) (hj : j ≤ i) :
      dig (y%top) j ≤ dig high j + dig x j ∧
      dig high j + dig x j < dig (y%top) j + 65536 := by
    have l := hj.trans_lt hi
    rw [trim _ _ l, (constants ⟨j,l⟩).1]
    have := hx j hj
    have := hy j hj
    omega
  rw [subRow, pos_ok _ _ hi, lanes h b, trim y i hi, (constants ⟨i,hi⟩).1]
  omega

private lemma next_ok (x i : ℕ) (hi : i < 3994)
    (hx : ∀ j ≤ i+1, dig x j < 32768) :
    dig (nextRow x) i = ((dig x (i+1) : ℤ) - dig x i).natAbs := by
  have lr (j : ℕ) (hj : j ≤ i) : dig (subRow (x/65536) x) j = dig x (j+1) - dig x j := by
    rw [sub_ok _ _ _ (by omega) (fun u hu => by rw [drop_one]; exact hx _ (by omega))
      (fun u hu => hx _ (by omega)), drop_one]
  have rl (j : ℕ) (hj : j ≤ i) : dig (subRow x (x/65536)) j = dig x j - dig x (j+1) := by
    rw [sub_ok _ _ _ (by omega) (fun u hu => hx _ (by omega))
      (fun u hu => by rw [drop_one]; exact hx _ (by omega)), drop_one]
  have h := lanes (x := subRow (x/65536) x) (y := subRow x (x/65536)) (z := 0)
    (i := i) (Nat.zero_le _) (by
      intro j hj
      rw [lr j hj, rl j hj, show dig 0 j = 0 by simp [dig]]
      have := hx j (by omega)
      have := hx (j+1) (by omega)
      omega)
  rw [Nat.sub_zero, lr i le_rfl, rl i le_rfl, show dig 0 i = 0 by simp [dig]] at h
  rw [nextRow, h]
  omega

set_option maxRecDepth 10000 in
private lemma model (eq : ∀ i < 3995, sieve 510 i = L i) :
    ∀ i < 3995, lucky i = L i := by
  have large : ∀ k : Fin 510, k.val+1 < L (k.val+1)-1 := by decide +kernel
  have fixed (k m i : ℕ) (hk : k ≤ m) (hm : m ≤ 510) (hi : i ≤ k+1) :
      sieve m i = sieve k i := by
    induction m, hk using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      have a : m+1 < L (m+1)-1 := large ⟨m,by omega⟩
      simp only [sieve, Nat.div_eq_of_lt (by omega : i < L (m+1)-1), add_zero, ih (by omega)]
  have spec (k : ℕ) (hk : k ≤ 510) (i : ℕ) : s k i = sieve k i := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      have e : s k (k+1) = L (k+1) := by
        rw [ih (by omega), ← fixed k 510 (k+1) (by omega) le_rfl le_rfl, eq _ (by omega)]
      rw [s, e, ih (by omega), sieve]
  have threshold : 3995 ≤ s 510 (510+1) - 1 := by
    rw [spec _ le_rfl, eq _ (by decide)]
    decide +kernel
  intro i hi
  rw [lucky_eq_s_of_lt 510 i (by omega), spec _ le_rfl, eq i hi]

private def seed := 65536^3995 + table / 65536 - table

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private lemma init (eq : ∀ i < 3995, lucky i = L i) (j : ℕ) (hu : j ≤ 3993) :
    (3 ≤ j → (dig seed j : ℤ) = gilbreath (b 2) 1 j) ∧ dig seed j < 32768 := by
  have gaps : ∀ i : Fin 3994, L i.val ≤ L (i.val+1) ∧ L (i.val+1) < L i.val + 32768 := by
    decide +kernel
  have zero (i : ℕ) (hi : i ≤ j) : dig (65536^3995) i = 0 := by
    have hd : 65536^i*65536 ∣ 65536^3995 := by
      rw [← pow_succ]; exact pow_dvd_pow _ (show i+1 ≤ 3995 by omega)
    rw [dig, ← Nat.mod_mul_right_div_self, Nat.mod_eq_zero_of_dvd hd, Nat.zero_div]
  have h : table ≤ 65536^3995 + table / 65536 := by decide +kernel
  have t := lanes (i := j) h (by
    intro i hi
    rw [drop_one, zero i hi, zero_add]
    obtain ⟨a,c⟩ := gaps ⟨i,by omega⟩
    exact ⟨a,c.trans_le (Nat.add_le_add_left (by decide) _)⟩)
  rw [zero j le_rfl,zero_add,drop_one] at t
  change dig seed j = L (j+1) - L j at t
  have a : L j ≤ L (j+1) ∧ L (j+1) < L j + 32768 := gaps ⟨j,by omega⟩
  refine ⟨fun hj => ?_,by omega⟩
  rw [t,gilbreath,gilbreath,gilbreath]
  simp only [b,if_neg (show j+1 ≠ 0 by omega),if_neg (show j ≠ 0 by omega),
    if_neg (show j+1 ≠ 2 by omega),if_neg (show j ≠ 2 by omega),eq (j+1) (by omega), eq j (by omega) ]
  rw [abs_of_nonneg (by omega : 0 ≤ (L (j+1) : ℤ) - L j)]
  omega
private def row : ℕ → ℕ
  | 0 => seed
  | k+1 => nextRow (row k)

private lemma simulate (eq : ∀ i < 3995, lucky i = L i) (k j : ℕ) (h : k+j ≤ 3993) :
    (3 ≤ j → (dig (row k) j : ℤ) = gilbreath (b 2) (k+1) j) ∧ dig (row k) j < 32768 := by
  induction k generalizing j with
  | zero => exact init eq j (by omega)
  | succ k ih =>
    rw [row, next_ok _ j (by omega) (fun u hu => (ih u (by omega)).2)]
    obtain ⟨a,bnd⟩ := ih j (by omega)
    obtain ⟨c,d⟩ := ih (j+1) (by omega)
    refine ⟨fun hj => ?_, by omega⟩
    rw [gilbreath, Int.natCast_natAbs, a hj,c (by omega)]

private lemma check (i : ℕ) (hi : i < 3948) : dig (row 46) i ≤ 2 := by
  have small : row 46 % 65536^3948 =
      (row 46 &&& (ones*2)) % 65536^3948 := by decide +kernel
  have tr (x : ℕ) : dig (x%65536^3948) i = dig x i := by
    have hd : 65536^i * 65536 ∣ 65536^3948 := by
      rw [← pow_succ]; exact pow_dvd_pow _ hi
    rw [dig, dig, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
      Nat.mod_mul_right_div_self]
  have di : dig (ones*2) i = 2 := by
    unfold ones
    exact repeatDigit 2 3994 i (by decide) (by omega)
  have e := congrArg (fun x => dig x i) small
  rw [tr, tr, band, di] at e
  exact e.le.trans Nat.and_le_right

-- Each diagonal entry is bounded by the next one plus its left neighbor.
private lemma diagonal (i t : ℕ) (ht : t ≤ i) :
    gilbreath (b 2) 1 (i+1) ≤ gilbreath (b 2) (1+t) (i+1-t) +
      ∑ j ∈ Finset.range t, gilbreath (b 2) (1+j) (i-j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    refine (ih (by omega)).trans ?_
    have step (k n : ℕ) : gilbreath (b 2) (k+1) n =
        |gilbreath (b 2) k (n+1) - gilbreath (b 2) k n| := by rw [gilbreath]
    rw [Finset.sum_range_succ, show i+1-(t+1) = i-t by omega,
      show 1+(t+1) = 1+t+1 by omega, step (1+t), show i+1-t = i-t+1 by omega]
    linarith [le_abs_self (gilbreath (b 2) (1+t) (i-t+1) - gilbreath (b 2) (1+t) (i-t))]

private theorem budget (eq : ∀ i < 3995, sieve 510 i = L i) :
    OMA.R_oeis_a000959_R5_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro i lo hi
  refine (diagonal i 46 (by omega)).trans (add_le_add ?_ ?_)
  · have e := (simulate (model eq) 46 (i+1-46) (by omega)).1 (by omega)
    have h : dig (row 46) (i+1-46) ≤ 2 := check _ (by omega)
    change gilbreath (b 2) (46+1) (i+1-46) ≤ 2
    omega
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun j _ _ => row_nonneg _ _ (by omega))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
private lemma p0 : Slice 0 499 :=
  (pair 249 250 (pair 124 125 (pair 62 62 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
private lemma p499 : Slice 499 499 :=
  (pair 249 250 (pair 124 125 (pair 62 62 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
private lemma p998 : Slice 998 499 :=
  (pair 249 250 (pair 124 125 (pair 62 62 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
private lemma p1497 : Slice 1497 500 :=
  (pair 250 250 (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
private lemma p1997 : Slice 1997 499 :=
  (pair 249 250 (pair 124 125 (pair 62 62 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
private lemma p2496 : Slice 2496 500 :=
  (pair 250 250 (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
private lemma p2996 : Slice 2996 499 :=
  (pair 249 250 (pair 124 125 (pair 62 62 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
private lemma p3495 : Slice 3495 500 :=
  (pair 250 250 (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel)))
    (pair 125 125 (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))
    (pair 62 63 (by unfold Slice; decide +kernel)
    (by unfold Slice; decide +kernel))))

private lemma allValues (i : ℕ) (hi : i < 3995) : sieve 510 i = L i := by
  have H : Slice 0 3995 :=
    (pair 1997 1998 (pair 998 999 (pair 499 499 p0
    p499)
    (pair 499 500 p998
    p1497))
    (pair 999 999 (pair 499 500 p1997
    p2496)
    (pair 499 500 p2996
    p3495)))
  have e := H ⟨i,hi⟩
  simpa only [zero_add] using e

end Lucky

theorem OMA.solution : OMA.R_oeis_a000959_R5_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact Lucky.budget Lucky.allValues

