# Связь положений книги с общим решением

[Итоговый снимок](BookJointTheoryScope.tsv) содержит 272 прямых вхождения по позициям в совокупное доказательство, 256 различных теорем. [Описание](BookJointTheory.md) разграничивает проверку связей и вывод о совместимости.

Для [выбора нескольких действий](BookChoiceGroupsComplete.md) проверены зависимости шести теорем от 1.4/1, 1.4/2, 1.5/§ и 1.6/2 через план 105 параграфов.

## Что проверено по всему тексту

[Таблица зависимостей](PointLinks.tsv) содержит 272 строки по [указателю издания 2016 года](Points.md). В каждой строке сопоставлены выбранная теорема о положении книги и локальная теорема, зарегистрированная для данного параграфа в [реестре](Paragraphs.lean). Для 105 параграфов используются 82 разные локальные теоремы. Lean проверяет соответствие типа каждой из них записи реестра.

| Глава | Позиций | Без общего определения | Общее определение встречается только в одной из 82 моделей | Ссылка в доказательстве witness105 |
|---|---:|---:|---:|---:|
| 1 | 14 | 7 | 4 | 6 |
| 2 | 68 | 19 | 42 | 4 |
| 3 | 80 | 21 | 38 | 8 |
| 4 | 41 | 9 | 13 | 13 |
| 5 | 47 | 5 | 22 | 12 |
| 6 | 22 | 5 | 15 | 9 |
| Всего | 272 | 66 | 134 | 52 |

Последний столбец учитывается независимо. Числа описывают устройство формул и доказательств. По ним нельзя установить долю юридических положений, переведённых полно и правильно.

### Как читать таблицу

* `selected` и `registered` указывают две теоремы. От каждого утверждения [скрипт](verify-links.py) идёт по константам в его типе, затем по телам определений. Через общую таблицу всех параграфов путь закрыт. Поля структур, типы, конструкторы и доказательства не разворачиваются. Для сравнения оставлены публичные именованные определения проекта за вычетом общей инфраструктуры Consistency и вспомогательных имён по фильтру named.
* `shared` показывает общее определение, встречающееся в наименьшем числе локальных моделей. Число таких моделей дано в `models`. При равенстве выбирается наименьшая сумма длин путей, затем имя по алфавиту. Длины путей приведены в `pointDistance` и `modelDistance`. Прочерк означает отсутствие совпадения по этому способу поиска.
* `inProof` проверяет отдельный вопрос. Можно ли от тела хотя бы одной из двадцати трёх теорем witness105 в [BookClaimSeriesTests](BookClaimSeriesTests.lean), [BookClaimPrecision](BookClaimPrecision.lean), [BookClaimExposure](BookClaimExposure.lean), [BookClaimCausation](BookClaimCausation.lean), [BookClaimRevision](BookClaimRevision.lean), [BookClaimFrameJoint](BookClaimFrameJoint.lean), [BookClaimFrameFamily](BookClaimFrameFamily.lean), [BookClaimCessionTests](BookClaimCessionTests.lean), [BookClaimTwoTests](BookClaimTwoTests.lean), [BookClaimPartialTests](BookClaimPartialTests.lean), [BookClaimChannelsTests](BookClaimChannelsTests.lean), [BookClaimMixedTests](BookClaimMixedTests.lean), [BookClaimMixedUnits](BookClaimMixedUnits.lean), [BookClaimRationalTests](BookClaimRationalTests.lean), [BookClaimRationalFraction](BookClaimRationalFraction.lean), [BookClaimSetoffTests](BookClaimSetoffTests.lean), [BookClaimBookTests](BookClaimBookTests.lean), [BookClaimReleaseModel](BookClaimReleaseModel.lean), [BookClaimReplayTests](BookClaimReplayTests.lean), [BookClaimMutualTests](BookClaimMutualTests.lean), [BookClaimMutualBridge](BookClaimMutualBridge.lean), [BookClaimLimit](BookClaimLimit.lean) и [BookClaimOrderJoint](BookClaimOrderJoint.lean) по телам констант проекта дойти до выбранной теоремы? При обходе учитываются вспомогательные леммы Lean в пространстве имён Audit, включая BookClaimPartialJoint._auxLemma.1. Здесь также исключён переход через Paragraphs.certificate. Ссылка может относиться к частному следствию теоремы. Отсутствие ссылки совместимо с другим доказательством того же вывода.

Например, в позиции 1.1/2 совпало сравнение моментов времени, встречающееся в 73 локальных моделях. Связь основания выплаты с личностью кредитора отдельно проверена в [общей модели назначения платежей](BookClaimPosting.md). В позициях 1.1/1 и 1.1/3 совпадений определений нет, но обе теоремы применены при выводе о конкретном предъявлении по гарантии.

## Добросовестность и независимая гарантия

### Сарбаш, глава 1 § 1 пункт 3, с. 18

В примере Сарбаша бенефициар уже получил исполнение от принципала и всё же требует платёж по независимой гарантии. Автор различает формальное право на предъявление и недобросовестность такого поведения. Основание оценки состоит в том, что повторное получение денег не служит обеспечительной цели. Вопросы проверки документов и приостановления рассмотрены [отдельно](BookDoubt.md). Позднейшая судебная практика здесь не привлекается.

### Наша реконструкция

Использовано банковское дело ledger105. На десятый день остаток по поставке равен 290. Требование отправлено на двенадцатый день в момент 1 и получено на тринадцатый день в момент 1. [inFile](BookPointLinks.lean) извлекает из решения по тому же делу три результата. Пакет предъявлен, после приостановления принято решение платить, на заключительном срезе при лимите 400 непогашенного требования по гарантии уже нет.

Добавлен отдельный список платежей по основному долгу после десятого дня. Учитываются только поступления от принципала тому же бенефициару по тому же долгу. Сведения о полном исполнении извне не подменяют данные о платеже банка. Предполагаются полнота списка возможных платежей, отсутствие новых начислений и независимость спорных записей. Один идентификатор означает один перевод. При повторе идентификатора проверка review возвращает ошибку до оценки суммы.

[Расчёт](BookPointLinks.lean) различает момент исполнения и момент получения доказательства. Подтверждённая сумма включает подтверждённые платежи строго до отправки. Верхняя граница включает также не опровергнутые платежи с неизвестным результатом и платежи с совпадающей отметкой времени. Совпадение оставляет порядок спорным. Платежи после отправки исключаются. Оценка поведения относится к уже состоявшемуся предъявлению, при котором иных оснований повторного получения не задано.

| Сведения о поступлениях | Вывод о полном исполнении до предъявления |
|---|---|
| Получено 190, сведения об остальных 100 станут известны на день 16 | До дня 16 обе версии возможны |
| На день 16 подтверждено, что 100 поступили на день 12 в момент 0 | Исполнение установлено |
| Платёж 100 имеет ту же отметку, что отправка | Порядок остаётся спорным |
| Остальные 100 перечислил банк либо они поступили после отправки | Этот список исключает полное исполнение до отправки |

Отрицательный ответ исключает только исследованное основание недобросовестности. Вывод о правомерности по всем основаниям из него не следует.

[breach_iff и report](BookPointLinks.lean) связывают полноту исполнения с нарушением обязанности воздержаться от предъявления. Применён общий вывод о нарушении запрета из примера с магазином и правило поведения из шести примеров. [stable](BookPointLinks.lean) доказывает устойчивость определённого ответа при расширении доступных сведений в одном и том же списке. Исправление фактических ошибок и появление новых записей выходят за пределы этой теоремы.

[extract и liftEvery](BookPointBank.lean) сохраняют выбранные данные и ответы модели 105 параграфов. Факт предъявления читается из поля результата о пакете. При фиксированных данных банка оценка поведения может быть открытой при неизменном решении о платеже. [joint105](BookPointBank.lean) сохраняет критерий существования общего решения для обоих режимов выбора. Сведения о поступлениях не передаются обратно банку как новое основание отказа, не устанавливают автоматически размер убытков и не заменяют доказательства причинной связи.

## Воспроизведение на gpubox

После сборки в корне проекта выполните

```bash
../obligations-lean-materials/work bash Audit/check-links.sh
../obligations-lean-materials/work bash Audit/receipt6144-grid.sh
```

[Независимый перебор](receipt6144-grid.sh) проверяет все допустимые сочетания двух записей в заданной сетке, три даты оценки и перестановку записей. Из 6 144 наборов отклонены 1 024 повтора идентификатора, в 2 003 случаях неопределённость снята к последней дате, в 701 сохранилась. Расчёт по границам в Lean совпал с перебором версий в Python.

## Письмо приобретателя

Для [дела с конкурирующими уступками](BookNoticeCoverage.md) дополнительно проверяются пути от mailed105 к позициям 4.1/3 и 4.4/1. Применение доказано на датах и суммах того же дела. Оба положения уже входили в подсчёт по witness105, поэтому значение 52 сохраняется.

## Платёж конкуренту

[Проверка при известной и неизвестной сумме зачёта](BookAwardComplete.md) требует путей от обеих теорем credit105 и unknown105 к позициям 4.1/3, 4.4/1 и 4.11/4. Все три позиции уже учтены в столбце witness105.

## Ответственность цедента

[Две уступки](BookSellerComplete.md) добавляют проверку путей от seller105 и uniqueSeller к 4.10/1 и 4.11/3 на данных общего дела. Подсчёт по исходной теореме witness105 остаётся прежним. Для позиции 4.11/3 различаются отсутствие общего определения в исходном сопоставлении и прямое применение ограничения затрат в новой теореме.

## Депозит и однородные требования

[Совместная проверка](BookLodgeClaimsComplete.md) связывает пункты 2.15/1–3 и 2.24/1–2 с возвратом цены и убытками из главы 4. Для оснований депозита все четыре подпункта используют одну теорему cause. Отдельный пример 2.24/3 касается оплаты покупки. Здесь деньги вносит продавец по требованиям покупателя.

## Дробные доли депозита

[Запрос по вариантам восприятия](BookLodgeScaleComplete.md) проверяется через зависимости от положений 2.15/3, 2.24/1–2, 4.10/1 и 4.11/3–4. Скрипт проверяет также применение теорем о минимальном множителе и совпадении ответов после пересчёта.

## Единый исход для нескольких записей

[Проверка троек и пятёрок](BookJointRecordsComplete.md) использует прежние доказательства из глав 2 и 4 и дополнительно требует свидетельства распределения платежа по § 15 на тех же суммах. Отдельно проверены пути к двум доказательствам о пределах числа записей и к проверке общего остатка.

## Выводы из одной версии фактов

Для [общего исхода и диагностики](BookRuleClosureComplete.md) проверяются пути к положениям 2.15/3, 2.24/1–2, 4.10/1 и 4.11/3–4. В обеих теоремах проверяются зависимости от дневного расчёта, проверки тарифа, распределения платежа и вывода об остатке.

## Источники требований к исполнению

Для [единого решения при уточнении источника](BookSourceOrdersComplete.md) дополнительно проверяются зависимости от 1.2/1 и 2.1/§. Для uniform105 прослеживаются пути к полному сертификату и проверке произвольного множества запросов по гл. 3 § 12. Для moving105 и shared105 проверены пути к построению ветвей и проверке списков. Эти пути не входят в историческую выборку из 23 теорем в таблице выше.

## Общие факты при выборе источников

Для [покупателя и подрядчика](BookRemedyRegisterComplete.md) проверяется зависимость общих критериев от 1.4/1, 1.4/2, 1.5/§ и 1.6/2. Эти проверки выполняются отдельно от исторической таблицы.

Для [авторской ветви запросов](BookAuthorSourcesComplete.md) проверяются зависимости от 1.2/1, 2.1/§, 1.4/2, 1.6/1 и 1.6/2. Связь проверяется через извлечение одной ведомости и доказательство о первом допустимом сообщении. Это дополнительная проверка вне исторического подсчёта таблицы.

Для [связанных запросов](BookSharedSourcesComplete.md) проверены зависимости от 1.2/1 и 2.1/§, от критерия полного сертификата ведомости и проверки произвольного множества сумм. Отдельно проверен путь от conflict105 к доказательству о двух строках.

[Общие границы доказательства](ConsistencyStatus.md)

## Зависимости критерия общей ведомости

[Отдельная таблица](BookChoiceScope.tsv) показывает, какие выбранные теоремы встречаются в доказательствах, использующих BookGround.full105. Здесь рассмотрены все 276 теорем с именем, оканчивающимся на 105, для которых обнаружена такая зависимость. Транзитивный обход тел доказательств исключает общий Paragraphs.certificate, как и основная проверка выше.

* В доказательстве [accepted105](BookChoiceGroupsTogether.lean) встречаются выбранные теоремы по 21 позиции. Прямой и обратный обходы дали один список.
* Для 80 позиций путь нашёлся хотя бы в одном из 276 доказательств. Для остальных 192 в этом срезе пути нет. Возможны другие формулировки того же положения, другие имена итоговых теорем и самостоятельные доказательства.
* Например, для 1.2/2 и 1.2/3 требуется отдельно проверить связь условий применения общих правил с общей ведомостью. Отсутствие пути само по себе не доказывает пробел в содержании или противоречие.

Для воспроизведения из корня проекта выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/choicegroupsshared/edges.tsv | cmp Audit/BookChoiceScope.tsv -`. Снимок относится к прогону с BookChoiceGroupsTogether.

## Обновление после проверки § 2 главы 1

В [следующем снимке](BookPriorityScope.tsv) по тому же правилу отобрано 283 теоремы. [audit105](BookPrioritySheetComplete.md) использует выбранные доказательства по 24 позициям, включая все три пункта § 2 главы 1. В объединении путей теперь 82 позиции. Добавились 1.2/2 и 1.2/3. Прежние 80 позиций сохранились. По 190 позициям в этом срезе путь не обнаружен. В частности, остаётся проверить связь примера с названным поручителем в 1.3/3 с данными общей ведомости.

Воспроизведение на gpubox из корня проекта выполняется командой `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/prioritysheet/edges.tsv Obligations.Audit.BookPrioritySheet.audit105 | cmp Audit/BookPriorityScope.tsv -`. Исторический снимок BookChoiceScope.tsv и таблица по witness105 выше относятся к другим проверкам.

## Обновление после проверки названного поручителя

В [снимке по поручительству](BookNamedBondScope.tsv) 290 теорем с тем же критерием отбора. [crossing105](BookNamedBondComplete.md) использует выбранные доказательства по 29 позициям. Для проверки письменной формы в примере общего поручительства служит отдельная forms105. Вместе пути от 290 теорем охватывают 86 позиций. Сохранились прежние 82 и добавились 1.3/3, 3.6/3, 3.7/§ и 3.8/1. Для 186 позиций в этом срезе путь не найден. Ближайшие из них по порядку книги касаются соглашения кредиторов и его действия в отношении должника в главе 2 § 2.

Проверить таблицу можно командой `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/namedbond/edges.tsv Obligations.Audit.BookNamedBond.crossing105 | cmp Audit/BookNamedBondScope.tsv -`.

## Обновление после проверки соглашения кредиторов

В [снимке по соглашению кредиторов](BookPactRegisterScope.tsv) 296 теорем по тому же критерию. [post105](BookPactRegisterComplete.md) использует выбранные доказательства по 31 позиции, включая все три пункта § 2 главы 2. В объединении путей 88 позиций. Сохранились все прежние 86 и добавились 2.2/1 и 2.2/3. В этом срезе для 184 позиций путь не найден. Ближайшая из них по порядку книги относится к распределению расходов на исполнение в § 3 главы 2.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/pactregister/edges.tsv Obligations.Audit.BookPactRegister.post105 | cmp Audit/BookPactRegisterScope.tsv -`.

В [снимке по расходам](BookCostRegisterScope.tsv) 299 теорем с тем же критерием зависимости от общего плана. [decision105](BookCostRegisterComplete.md) использует 32 выбранные позиции. В совокупности встречаются 89 из 272, добавился § 3 главы 2. Для 183 позиций такой связи пока нет. Эта метрика описывает граф доказательств и сама по себе не устанавливает полноту формализации.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/costregister/edges.tsv Obligations.Audit.BookCostRegister.decision105 | cmp Audit/BookCostRegisterScope.tsv -`.

В [снимке по односторонним действиям](BookActRegisterScope.tsv) 303 теоремы с зависимостью от общего плана. [open105](BookActRegisterComplete.md) использует 35 выбранных позиций. В совокупности встречаются 92 из 272. Добавились три пункта § 4 главы 2. Для 180 позиций этой связи пока нет. Подсчёт зависимостей сам по себе не доказывает полноту модели.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/actregister/edges.tsv Obligations.Audit.BookActRegister.open105 | cmp Audit/BookActRegisterScope.tsv -`.

В [снимке по исполнению по частям](BookPartRegisterScope.tsv) 308 теорем с зависимостью от общего плана. [examples105](BookPartRegisterComplete.md) использует 36 выбранных позиций. В совокупности встречаются 93 из 272. Добавился § 5 главы 2. Для 179 позиций такая связь пока не подтверждена. Подсчёт зависимостей не устанавливает полноту передачи содержания книги.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/partregister/edges.tsv Obligations.Audit.BookPartRegister.examples105 | cmp Audit/BookPartRegisterScope.tsv -`.

В [снимке по надлежащему получателю](BookReceiveRegisterScope.tsv) 315 теорем с зависимостью от общего плана. [later105](BookReceiveRegisterComplete.md) использует 38 выбранных позиций. В совокупности встречаются 95 из 272. Добавились оба пункта § 6 главы 2. Для 177 позиций такая связь пока не подтверждена. Это подсчёт зависимостей доказательств, полнота модели требует отдельной проверки.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/receiveregister/edges.tsv Obligations.Audit.BookReceiveRegister.later105 | cmp Audit/BookReceiveRegisterScope.tsv -`.

В [снимке по исполнению третьим лицом](BookThirdRegisterScope.tsv) 319 теорем с зависимостью от общего плана. [boundary105](BookThirdRegisterComplete.md) использует 44 выбранные позиции. В совокупности встречается 101 из 272. Добавились шесть пунктов § 7 главы 2. Для 171 позиции такая связь пока не подтверждена. Подсчёт зависимостей не устанавливает полноту формализации.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/thirdregister/edges.tsv Obligations.Audit.BookThirdRegister.boundary105 | cmp Audit/BookThirdRegisterScope.tsv -`.

В [снимке по срокам](BookTermRegisterScope.tsv) с общим планом связаны 323 теоремы. [persistence105](BookTermRegisterComplete.md) использует 46 выбранных позиций. Вместе доказательства затрагивают 103 из 272 позиций, включая оба пункта § 8 главы 2. Для 169 позиций такая связь ещё не подтверждена. Это показатель зависимостей доказательств.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/termregister/edges.tsv Obligations.Audit.BookTermRegister.persistence105 | cmp Audit/BookTermRegisterScope.tsv -`.

В [снимке по досрочному исполнению](BookEarlyRegisterScope.tsv) с общим планом связаны 327 теорем. [boundary105](BookEarlyRegisterComplete.md) использует 47 выбранных позиций. Вместе доказательства затрагивают 104 из 272 позиций, включая положение § 9 главы 2. Для 168 позиций такая связь ещё не подтверждена. Подсчёт зависимостей не устанавливает полноту модели.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/earlyregister/edges.tsv Obligations.Audit.BookEarlyRegister.boundary105 | cmp Audit/BookEarlyRegisterScope.tsv -`.

В [снимке по месту исполнения](BookSiteRegisterScope.tsv) с общим планом связана 331 теорема. [boundary105](BookSiteRegisterComplete.md) использует 55 выбранных позиций. Вместе доказательства затрагивают 112 из 272 позиций, включая все восемь позиций § 10 главы 2. Для 160 позиций такая связь ещё не подтверждена. Шесть частных правил используют одну теорему о первоначальном месте. Это подсчёт зависимостей, а не доказательство полноты формализации.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/siteregister/edges.tsv Obligations.Audit.BookSiteRegister.boundary105 | cmp Audit/BookSiteRegisterScope.tsv -`.

В [снимке по валюте денежных обязательств](BookFXRegisterScope.tsv) с общим планом связаны 335 теорем. [boundary105](BookFXRegisterComplete.md) использует 58 выбранных позиций. Вместе доказательства затрагивают 115 из 272 позиций, включая три пункта § 11 главы 2. Для 157 позиций такая связь ещё не подтверждена. Наличие зависимости не устанавливает полноту общей модели.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/fxregister/edges.tsv Obligations.Audit.BookFXRegister.boundary105 | cmp Audit/BookFXRegisterScope.tsv -`.

В [снимке по плате за пользование деньгами](BookYieldRegisterScope.tsv) с общим планом связаны 340 теорем. [boundary105](BookYieldRegisterComplete.md) использует 60 выбранных позиций. В совокупности подтверждена связь со 116 из 272 позиций. Пункт 2.12/1 встречался ранее, пункт 2.12/2 добавился при проверке капитализации. Для 156 позиций такая связь ещё не подтверждена. Подсчёт зависимостей не устанавливает полноту общей модели.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/yieldregister/edges.tsv Obligations.Audit.BookYieldRegister.boundary105 | cmp Audit/BookYieldRegisterScope.tsv -`.

В [снимке по содержанию](BookLivingRegisterScope.tsv) с общим планом связаны 344 теоремы. [boundary105](BookLivingRegisterComplete.md) использует 61 выбранную позицию. В совокупности подтверждена связь со 117 из 272 позиций, включая добавившуюся 2.13/§. Для 155 позиций такая связь ещё не подтверждена. Подсчёт зависимостей не устанавливает полноту общей модели.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/livingregister/edges.tsv Obligations.Audit.BookLivingRegister.boundary105 | cmp Audit/BookLivingRegisterScope.tsv -`.

В [снимке по очерёдности](BookQueuePeriodsScope.tsv) с общим планом связаны 348 теорем. [boundary105](BookQueuePeriodsComplete.md) использует 63 выбранные позиции, включая 2.14/§, 2.15/1 и 2.15/2. Эти позиции уже встречались в других доказательствах. Совокупное число осталось равным 117 из 272. Для 155 позиций такая связь ещё не подтверждена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/queueperiods/edges.tsv Obligations.Audit.BookQueuePeriods.boundary105 | cmp Audit/BookQueuePeriodsScope.tsv -`.

В [снимке по выбору и замене](BookElectionCourseScope.tsv) с общим планом связаны 353 теоремы. [boundary105](BookElectionCourseComplete.md) использует 66 выбранных позиций, включая все четыре из §§ 16–17 главы 2. Впервые подтверждены связи для 2.16/1, 2.16/2 и 2.17/1. Две позиции § 16 опираются на одну теорему о переходе права выбора. Всего подтверждены связи со 120 из 272 позиций. Для 152 позиций связь ещё не установлена. Это подсчёт зависимостей доказательств, полнота модели требует отдельной проверки.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/electioncourse/edges.tsv Obligations.Audit.BookElectionCourse.boundary105 | cmp Audit/BookElectionCourseScope.tsv -`.

В [снимке по множественности лиц](BookSharedMatrixScope.tsv) с общим планом связаны 358 теорем. [boundary105](BookSharedMatrixComplete.md) использует 69 выбранных позиций. Впервые подтверждены связи для 2.18/§, 2.19/1 и 2.19/2. Всего подтверждены связи со 123 из 272 позиций. Для 149 позиций такая связь ещё не установлена. Эта проверка отражает использование доказательств и не устанавливает полноту модели.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/sharedmatrix/edges.tsv Obligations.Audit.BookSharedMatrix.boundary105 | cmp Audit/BookSharedMatrixScope.tsv -`.

В [снимке по солидарным должникам](BookSolidaryCutsScope.tsv) с общим планом связаны 364 теоремы. [boundary105](BookSolidaryCutsComplete.md) использует 70 выбранных позиций. Впервые подтверждены связи для 2.20/1 и 2.21/§. Позиция 2.20/2 встречалась ранее. Всего подтверждены связи со 125 из 272 позиций. Для 147 позиций такая связь ещё не установлена. Этот показатель отражает зависимости доказательств.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/solidarycuts/edges.tsv Obligations.Audit.BookSolidaryCuts.boundary105 | cmp Audit/BookSolidaryCutsScope.tsv -`.

В [снимке по регрессу](BookRecourseCutsScope.tsv) с общим планом связаны 369 теорем. [boundary105](BookRecourseCutsComplete.md) использует 73 выбранные позиции. Впервые подтверждены связи для 2.22/2 и 2.22/3. Позиция 2.22/1 встречалась ранее. Всего подтверждены связи со 127 из 272 позиций. Для 145 позиций такая связь ещё не установлена. Этот показатель отражает зависимости доказательств.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/recoursecuts/edges.tsv Obligations.Audit.BookRecourseCuts.boundary105 | cmp Audit/BookRecourseCutsScope.tsv -`.

В [снимке по солидарным кредиторам](BookCreditorCutsScope.tsv) с общим планом связаны 372 теоремы. [boundary105](BookCreditorCutsComplete.md) использует 71 выбранную позицию. Впервые подтверждены связи для 2.23/2, 2.23/3 и 2.23/4. Позиция 2.23/1 встречалась ранее. Всего подтверждены связи со 130 из 272 позиций. Для 142 позиций такая связь ещё не установлена. Этот показатель отражает зависимости доказательств.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/creditorcuts/edges.tsv Obligations.Audit.BookCreditorCuts.boundary105 | cmp Audit/BookCreditorCutsScope.tsv -`.

В [снимке по внесению в депозит](BookDepositCutsScope.tsv) с общим планом связаны 375 теорем. [boundary105](BookDepositCutsComplete.md) использует 78 выбранных позиций. Впервые подтверждена связь для 2.24/3. В одной теореме теперь используются все восемь позиций § 24. Всего подтверждены связи со 131 из 272 позиций. Для 141 позиции такая связь ещё не установлена. Этот показатель отражает зависимости доказательств.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/depositcuts/edges.tsv Obligations.Audit.BookDepositCuts.boundary105 | cmp Audit/BookDepositCutsScope.tsv -`.

В [снимке по обусловленному исполнению](BookTriggerCutsScope.tsv) с общим планом связаны 379 теорем. [boundary105](BookTriggerCutsComplete.md) использует 77 выбранных позиций. Впервые подтверждена связь для 2.25/§. Всего подтверждены связи со 132 из 272 позиций. Для 140 позиций такая связь ещё не установлена. Этот показатель отражает зависимости доказательств.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/triggercuts/edges.tsv Obligations.Audit.BookTriggerCuts.boundary105 | cmp Audit/BookTriggerCutsScope.tsv -`.

В [снимке по встречному исполнению](BookExchangeCutsScope.tsv) с общим планом связаны 384 теоремы. [boundary105](BookExchangeCutsComplete.md) использует 81 выбранную позицию. Впервые подтверждены связи для 2.26/1 и 2.26/4. Всего подтверждены связи со 134 из 272 позиций. Для 138 позиций такая связь ещё не установлена. [Разбивка по главам](BookExchangeCutsComplete.md) показывает охват доказательствами.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/exchangecuts/edges.tsv Obligations.Audit.BookExchangeCuts.boundary105 | cmp Audit/BookExchangeCutsScope.tsv -`.

В [снимке по обеспечению](BookAccessoryCutsScope.tsv) с общим планом связаны 388 теорем. [boundary105](BookAccessoryCutsComplete.md) использует 83 выбранные позиции. Впервые подтверждены связи для всех четырёх позиций § 1 главы 3. Всего подтверждены связи со 138 из 272 позиций. Для 134 позиций такая связь ещё не установлена. Этот показатель отражает зависимости доказательств.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/accessorycuts/edges.tsv Obligations.Audit.BookAccessoryCuts.boundary105 | cmp Audit/BookAccessoryCutsScope.tsv -`.

В [снимке по неустойке](BookPenaltyCutsScope.tsv) с общим планом связана 391 теорема. [boundary105](BookPenaltyCutsComplete.md) использует 91 выбранную позицию. Добавились восемь позиций §§ 2–5 главы 3. Всего подтверждены связи со 146 из 272 позиций. Для 126 позиций такая связь ещё не установлена. Этот показатель отражает зависимости доказательств.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/penaltycuts/edges.tsv Obligations.Audit.BookPenaltyCuts.boundary105 | cmp Audit/BookPenaltyCutsScope.tsv -`.

В [снимке по поручительству](BookSuretyCutsScope.tsv) с общим планом связаны 394 теоремы. [boundary105](BookSuretyCutsComplete.md) использует 90 выбранных положений. Добавилась позиция 3.8/4 об утрате обеспечения. Всего подтверждены связи со 147 из 272 позиций. Для 125 позиций такая связь ещё не установлена. Этот показатель отражает зависимости доказательств.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/suretycuts/edges.tsv Obligations.Audit.BookSuretyCuts.boundary105 | cmp Audit/BookSuretyCutsScope.tsv -`.

В [снимке по переходу прав](BookSubrogCutsScope.tsv) с общим планом связаны 397 теорем. [boundary105](BookSubrogCutsComplete.md) использует 98 выбранных положений. Добавились восемь позиций §§ 9–10 главы 3. Четыре из них связаны через контрольные примеры 3.9/3, 3.9/4, 3.10/1 и 3.10/2. Всего подтверждены связи со 155 из 272 позиций. Для 117 позиций такая связь ещё не установлена. Зависимость доказательств не гарантирует совместимость всех правил на одних фактах.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/subrogcuts/edges.tsv Obligations.Audit.BookSubrogCuts.boundary105 | cmp Audit/BookSubrogCutsScope.tsv -`.

В [снимке по извещениям](BookWarningCutsScope.tsv) с общим планом связаны 402 теоремы. [boundary105](BookWarningCutsComplete.md) использует 96 положений. Добавилась позиция 3.11/1 о последствиях непередачи доказательств. Всего подтверждены связи со 156 из 272 позиций. Для 116 позиций такая связь ещё не установлена. Снимок включает условные примеры и проверку их оснований.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/warningcuts/edges.tsv Obligations.Audit.BookWarningCuts.boundary105 | cmp Audit/BookWarningCutsScope.tsv -`.

В [снимке по прекращению поручительства](BookDischargeCutsScope.tsv) с общим планом связаны 407 теорем. [boundary105](BookDischargeCutsComplete.md) использует 101 положение. Добавились все шесть позиций § 12 главы 3. Контрольные примеры включают перевод долга и срок от 29 февраля. Всего подтверждены связи со 162 из 272 позиций. Для 110 позиций зависимость ещё не установлена. Обнаруженное расхождение двух расчётов выплаты описано отдельно.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/dischargecuts/edges.tsv Obligations.Audit.BookDischargeCuts.boundary105 | cmp Audit/BookDischargeCutsScope.tsv -`.

В [снимке по независимой гарантии](BookPromiseCutsScope.tsv) с общим планом связаны 411 теорем. [boundary105](BookPromiseCutsComplete.md) использует 104 положения. Добавились позиции 2–5 § 13 главы 3. Подтверждены связи со 166 из 272 позиций. Для 106 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/promisecuts/edges.tsv Obligations.Audit.BookPromiseCuts.boundary105 | cmp Audit/BookPromiseCutsScope.tsv -`.

В [снимке по независимости гарантии](BookAutonomyCutsScope.tsv) с общим планом связаны 416 теорем. [boundary105](BookAutonomyCutsComplete.md) использует 106 положений. Добавились позиции 1 и 2 § 14 главы 3. Подтверждены связи со 168 из 272 позиций. Для 104 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/autonomycuts/edges.tsv Obligations.Audit.BookAutonomyCuts.boundary105 | cmp Audit/BookAutonomyCutsScope.tsv -`.

В [снимке по отзыву гарантии](BookRevokeCutsScope.tsv) с общим планом связаны 421 теорема. [boundary105](BookRevokeCutsComplete.md) использует 110 положений. Добавились четыре позиции § 15 главы 3. Подтверждены связи со 172 из 272 позиций. Для 100 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/revokecuts/edges.tsv Obligations.Audit.BookRevokeCuts.boundary105 | cmp Audit/BookRevokeCutsScope.tsv -`.

В [снимке по уступке прав из гарантии](BookPairCutsScope.tsv) с общим планом связаны 425 теорем. [boundary105](BookPairCutsComplete.md) использует 112 положений. Добавились обе позиции § 16 главы 3. Подтверждены связи со 174 из 272 позиций. Для 98 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/paircuts/edges.tsv Obligations.Audit.BookPairCuts.boundary105 | cmp Audit/BookPairCutsScope.tsv -`.

В [снимке по началу действия гарантии](BookDispatchCutsScope.tsv) с общим планом связаны 430 теорем. [boundary105](BookDispatchCutsComplete.md) использует 113 положений. Добавилась позиция § 17 главы 3. Подтверждены связи со 175 из 272 позиций. Для 97 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/dispatchcuts/edges.tsv Obligations.Audit.BookDispatchCuts.boundary105 | cmp Audit/BookDispatchCutsScope.tsv -`.

В [снимке по предъявлению и рассмотрению](BookReviewCutsScope.tsv) с общим планом связаны 435 теорем. [boundary105](BookReviewCutsComplete.md) использует 118 положений. Добавились первая позиция § 18 и все три позиции § 19 главы 3. Подтверждены связи со 179 из 272 позиций. Для 93 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/reviewcuts/edges.tsv Obligations.Audit.BookReviewCuts.boundary105 | cmp Audit/BookReviewCutsScope.tsv -`.

В [снимке по приостановлению и убыткам](BookPauseCutsScope.tsv) с общим планом связаны 440 теорем. [boundary105](BookPauseCutsComplete.md) использует 123 положения. Добавились третья и четвёртая позиции § 21 главы 3. Подтверждены связи со 181 из 272 позиций. Для 91 позиции зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/pausecuts/edges.tsv Obligations.Audit.BookPauseCuts.boundary105 | cmp Audit/BookPauseCutsScope.tsv -`.

В [снимке по прекращению гарантии](BookCloseCutsScope.tsv) с общим планом связаны 444 теоремы. [boundary105](BookCloseCutsComplete.md) использует 129 положений. Добавились вторая позиция § 22 и три позиции § 23 главы 3. Подтверждены связи со 185 из 272 позиций. Для 87 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/closecuts/edges.tsv Obligations.Audit.BookCloseCuts.boundary105 | cmp Audit/BookCloseCutsScope.tsv -`.

В [снимке по задатку и двум долгам](BookEarnestCutsScope.tsv) число теорем, связанных с общим планом, достигло 448. [boundary105](BookEarnestCutsComplete.md) использует 139 положений. Добавились десять позиций §§ 25–27 главы 3. Подтверждены связи со 195 из 272 позиций. Для 77 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/earnestcuts/edges.tsv Obligations.Audit.BookEarnestCuts.boundary105 | cmp Audit/BookEarnestCutsScope.tsv -`.

В [снимке по переносу остатка к уступке](BookAssetCutsScope.tsv) число теорем, связанных с общим планом, достигло 452. [boundary105](BookAssetCutsComplete.md) использует 140 положений. Добавились § 28 главы 3, четвёртая позиция § 1 и § 2 главы 4. Связи подтверждены для 198 из 272 позиций. Для 74 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/assetcuts/edges.tsv Obligations.Audit.BookAssetCuts.boundary105 | cmp Audit/BookAssetCutsScope.tsv -`.

В [снимке по двум уступкам](BookPaperCutsScope.tsv) число теорем, связанных с общим планом, достигло 460. [boundary105](BookPaperCutsComplete.md) использует 141 положение. Добавились третья позиция § 4 и § 5 главы 4. Связи подтверждены для 200 из 272 позиций. Для 72 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/papercuts/edges.tsv Obligations.Audit.BookPaperCuts.boundary105 | cmp Audit/BookPaperCutsScope.tsv -`.

В [снимке по двум основаниям перехода](BookAssentCutsScope.tsv) число теорем, связанных с общим планом, достигло 465. Число положений, использованных в [boundary105](BookAssentCutsComplete.md), составляет 147. Добавились обе позиции § 6 и четыре позиции § 7 главы 4. Связи подтверждены для 206 из 272 позиций. Для 66 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/assentcuts/edges.tsv Obligations.Audit.BookAssentCuts.boundary105 | cmp Audit/BookAssentCutsScope.tsv -`.

В [снимке по будущей уступке](BookDateCutsScope.tsv) 468 теорем связаны с общим планом. В [boundary105](BookDateCutsComplete.md) использовано 148 позиций. Добавились четыре позиции §§ 8–9 главы 4. Связи подтверждены для 210 из 272 позиций. Для 62 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/datecuts/edges.tsv Obligations.Audit.BookDateCuts.boundary105 | cmp Audit/BookDateCutsScope.tsv -`.

В [снимке по цене и передаче полученного](BookPriceCutsScope.tsv) 474 теоремы связаны с общим планом. В [boundary105](BookPriceCutsComplete.md) использовано 149 позиций. Добавились первые две позиции § 10 главы 4, третья была связана ранее. Связи подтверждены для 212 из 272 позиций. Для 60 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/pricecuts/edges.tsv Obligations.Audit.BookPriceCuts.boundary105 | cmp Audit/BookPriceCutsScope.tsv -`.

В [снимке по ответственности цедента](BookRiskCutsScope.tsv) 478 теорем связаны с общим планом. В [boundary105](BookRiskCutsComplete.md) использовано 153 позиции. Добавились первые три позиции § 11 главы 4. Связи подтверждены для 215 из 272 позиций. Для 57 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/riskcuts/edges.tsv Obligations.Audit.BookRiskCuts.boundary105 | cmp Audit/BookRiskCutsScope.tsv -`.

В [снимке по переводу долга](BookIncomingCutsScope.tsv) 482 теоремы связаны с общим планом. В [boundary105](BookIncomingCutsComplete.md) использовано 155 позиций. Добавились пять позиций §§ 12–13 главы 4. Связи подтверждены для 220 из 272 позиций. Для 52 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/incomingcuts/edges.tsv Obligations.Audit.BookIncomingCuts.boundary105 | cmp Audit/BookIncomingCutsScope.tsv -`.

В [снимке по передаче договора](BookPackageCutsScope.tsv) 486 теорем связаны с общим планом. В [boundary105](BookPackageCutsComplete.md) использовано 158 позиций. Добавились четыре позиции §§ 14–16 главы 4. Связи подтверждены для 224 из 272 позиций, включая все выбранные положения глав 1–4. Для 48 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/packagecuts/edges.tsv Obligations.Audit.BookPackageCuts.boundary105 | cmp Audit/BookPackageCutsScope.tsv -`.

В [снимке по убыткам заказчика](BookLossCutsScope.tsv) 489 теорем связаны с общим планом. В [boundary105](BookLossCutsComplete.md) использовано 162 позиции. Добавились восемь позиций §§ 1–3 главы 5. Связи подтверждены для 232 из 272 позиций. Для 40 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/losscuts/edges.tsv Obligations.Audit.BookLossCuts.boundary105 | cmp Audit/BookLossCutsScope.tsv -`.

В [снимке по остаткам долга](BookBalanceCutsScope.tsv) 492 теоремы связаны с общим планом. В [boundary105](BookBalanceCutsComplete.md) использовано 169 позиций. Добавились двенадцать позиций §§ 4–9 главы 5. Связи подтверждены для 244 из 272 позиций. Для 28 позиций зависимость ещё не установлена.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/balancecuts/edges.tsv Obligations.Audit.BookBalanceCuts.boundary105 | cmp Audit/BookBalanceCutsScope.tsv -`.

В [снимке по основаниям ответственности](BookFaultCutsScope.tsv) 496 теорем связаны с общим планом. В [boundary105](BookFaultCutsComplete.md) использовано 178 позиций. Добавились 15 позиций §§ 10–16 главы 5. Связи подтверждены для 259 из 272 позиций. Осталось 13 позиций главы 6.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/faultcuts/edges.tsv Obligations.Audit.BookFaultCuts.boundary105 | cmp Audit/BookFaultCutsScope.tsv -`.

В [снимке по прекращению](BookEndCutsScope.tsv) 499 теорем связаны с общим планом. В [boundary105](BookEndCutsComplete.md) использовано 185 позиций. Добавились 13 позиций главы 6. Связи подтверждены для 272 из 272 позиций. Это совокупный охват по доказательствам.

Для сверки выполните `python3 Audit/verify-scope.py ../obligations-lean-materials/verification/endcuts/edges.tsv Obligations.Audit.BookEndCuts.boundary105 | cmp Audit/BookEndCutsScope.tsv -`.
